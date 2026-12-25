import Langlands.Endoscopy.Generic.GermOrbits

/-! # Choosing the lower orbits and their distributions -/

namespace Langlands.Endoscopy.Generic
open MulAction MeasureTheory HarmonicAnalysis Tempered

/-- The lower indices are the orbits of the points of `N` outside the given
orbits; the regular distribution at the distinguished index is the given one. -/
theorem germOrbits.{g,i,o}: GermOrbitsStatement.{g,i,o} := by
  classical
  intro F _ _ _ _ G _ _ _ _ _ _ μ _ Y _ _ _ _ O _ x a₀ R₀ N d dim
    hf hs hx hd hl hm hq h₀ I
  let L := {y : Y // y ∈ N ∧ ∀ a, y ∉ orbit G (x a)}
  let f : L → Set Y := fun y => orbit G y.val
  have hk : (Set.range f).Finite := by
    apply hf.subset
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨y.val,y.property.1⟩,rfl⟩
  let K := Set.range f
  let z : K → Y := fun j => j.property.choose.val
  have hz (j : K) : z j ∈ N ∧ ∀ a, z j ∉ orbit G (x a) := j.property.choose.property
  have he (j : K) : orbit G (z j) = j.val := j.property.choose_spec
  let R : O → Distribution Y := fun a => if a = a₀ then R₀ else (hq _ (hx a)).choose
  let D : CharacterGerm.{i,0,o,0} I Y O :=
    { K := K, finite := hk.fintype, regular := R,
      lower := fun j => (hq _ (hz j).1).choose,
      dim := d, lowerDim := fun j => dim (z j), smaller := fun j => hl _ (hz j).1 (hz j).2,
      coeff := 0, lowerCoeff := 0 }
  refine ⟨D,z,rfl,ite_eq_left rfl,fun _ => rfl,?_,?_,?_,?_,
    fun j => (hq _ (hz j).1).choose_spec,?_,fun j => hm _ (hz j).1⟩
  · apply Set.Subset.antisymm
    · intro y hy
      by_cases h : ∃ a, y ∈ orbit G (x a)
      · exact Or.inl (Set.mem_iUnion.mpr h)
      let t : L := ⟨y,hy,not_exists.mp h⟩
      let j : K := ⟨f t,t,rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,orbit_eq_iff.mp (he j).symm⟩)
    · exact Set.union_subset (Set.iUnion_subset fun a => hs _ (hx a))
        (Set.iUnion_subset fun j => hs _ (hz j).1)
  · intro a j h
    exact (hz j).2 a (orbit_eq_iff.mp (orbit_eq_iff.mpr h).symm)
  · intro j k h
    exact Subtype.ext ((he j).symm.trans ((orbit_eq_iff.mpr h).trans (he k)))
  · intro a
    change QuotientOrbital μ (x a) (R a)
    unfold R
    split
    · subst a
      exact h₀
    · exact (hq _ (hx a)).choose_spec
  · intro a
    change OrbitModulus F G (x a) d
    rw [← hd a]
    exact hm _ (hx a)

end Langlands.Endoscopy.Generic
