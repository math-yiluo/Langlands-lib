import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange

/-! # Products of maximal compact subgroups -/

namespace Langlands.CompactIwasawa

/-- A product of maximal compact subgroups is a maximal compact subgroup of the product. -/
theorem isMaximalCompact_pi {I : Type*} {X : I → Type*}
    [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] (D : ∀ i, Subgroup (X i))
    (hD : ∀ i, IsMaximalCompact (D i)) :
    IsMaximalCompact (Subgroup.pi Set.univ D) := by
  classical
  refine ⟨isCompact_univ_pi (fun i => (hD i).1), fun L hL hle => ?_⟩
  refine le_antisymm (fun x hx => (Subgroup.mem_pi Set.univ).mpr fun i _ => ?_) hle
  let p := Pi.evalMonoidHom X i
  have hcompact : IsCompact (L.map p : Set (X i)) := hL.image (continuous_apply i)
  have hsub : D i ≤ L.map p := by
    intro a ha
    let y := Function.update (1 : ∀ j, X j) i a
    have hy : y ∈ Subgroup.pi Set.univ D := (Subgroup.mem_pi Set.univ).mpr fun j _ => by
      by_cases hj : j = i
      · subst j
        simpa only [y, Function.update_self] using ha
      · simpa only [y, Function.update_of_ne hj, Pi.one_apply] using (D j).one_mem
    exact ⟨y, hle hy, Function.update_self i a 1⟩
  exact (hD i).2 (L.map p) hcompact hsub ▸ (show p x ∈ L.map p from ⟨x, hx, rfl⟩)

end Langlands.CompactIwasawa
