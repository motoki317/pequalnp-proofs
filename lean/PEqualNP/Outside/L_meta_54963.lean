import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54963

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_54963

theorem PEqualNP.Outside.L_meta_54963 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (101182 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54963.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_54963.witness]
