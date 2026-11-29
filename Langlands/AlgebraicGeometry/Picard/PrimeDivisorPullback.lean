import Langlands.AlgebraicGeometry.Picard.PrimeDivisorEquations
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Prime divisors under flat morphisms with geometrically integral fibres -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.PrimeDivisor

open Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

private theorem lt_of_proper_generization {x z : X} (h : z ⤳ x) (hne : z ≠ x) : x < z :=
  lt_of_le_not_ge h fun hx ↦ hne (h.antisymm hx).eq

private theorem genericPoint_coheight [IsIntegral X] : Order.coheight (genericPoint X) = 0 :=
  Order.coheight_eq_zero.mpr (fun x _ ↦ genericPoint_specializes x)

/-- A point of coheight one on an integral scheme has just one proper generization. -/
theorem eq_genericPoint_of_proper_generization [IsIntegral X] {x z : X}
    (hx : Order.coheight x = 1) (hz : z ⤳ x) (hne : z ≠ x) : z = genericPoint X := by
  have hlt := (Order.coheight_le_coe_iff (x := x) (n := 1)).mp (by simp [hx])
    z (lt_of_proper_generization hz hne)
  have hm := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hlt)
  exact ((genericPoint_specializes z).antisymm (hm (genericPoint_specializes z))).eq.symm

variable [IsIntegral X] [IsIntegral Y] (q : Y ⟶ X) [Flat q]

/-- Flatness sends the generic point of the integral source to the generic point. -/
theorem map_genericPoint_eq : q (genericPoint Y) = genericPoint X := by
  obtain ⟨z, hz, hqz⟩ :=
    Flat.generalizingMap q (a := genericPoint Y) (genericPoint_specializes (q (genericPoint Y)))
  have hz' : z = genericPoint Y := (hz.antisymm (genericPoint_specializes z)).eq
  simpa only [hz'] using hqz

/-- A coheight-one point lying over a nongeneric point of the base lies over a
coheight-one point of the base. -/
theorem coheight_one_of_map_ne_genericPoint {y : Y} (hy : Order.coheight y = 1)
    (hx : q y ≠ genericPoint X) : Order.coheight (q y) = 1 := by
  apply le_antisymm
  · apply (Order.coheight_le_coe_iff (x := q y) (n := 1)).mpr
    intro z hz
    obtain ⟨w, hw, hwq⟩ := Flat.generalizingMap q (a := y) hz.le
    have hwy : w ≠ y := fun e ↦ hz.ne (by rw [← hwq, e])
    rw [← hwq, eq_genericPoint_of_proper_generization hy hw hwy,
      map_genericPoint_eq q, genericPoint_coheight]
    exact zero_lt_one
  · have h := Order.coheight_add_one_le
      (lt_of_proper_generization (genericPoint_specializes (q y)) hx.symm)
    rwa [genericPoint_coheight, zero_add] at h

variable [IsLocallyNoetherian X] [GeometricallyIntegral q] [UniversallyOpen q]

omit [IsIntegral Y] in
private theorem vanishingIdeal_support_of_isReduced (I : Y.IdealSheafData)
    [IsReduced I.subscheme] : vanishingIdeal I.support = I := by
  apply le_antisymm _ (le_support_iff_le_vanishingIdeal.mp le_rfl)
  obtain ⟨v, hv⟩ := ReducedSubscheme.exists_lift_vanishingIdeal I.subschemeι I.support
    (by rw [range_subschemeι])
  simpa only [hv, ker_subschemeι] using
    (Scheme.Hom.le_ker_comp v (vanishingIdeal I.support).subschemeι)

/-- The reduced closure of the image of a vertical prime divisor pulls back
to the reduced closure of that prime divisor. -/
theorem closureIdeal_comap_of_coheight_one {y : Y} (hy : Order.coheight y = 1)
    (hx : q y ≠ genericPoint X) :
    (closureIdeal (q y)).comap q = closureIdeal y := by
  let Z : Closeds X := ⟨closure {q y}, isClosed_closure⟩
  let J := closureIdeal (q y)
  let I := J.comap q
  have hZ : IsIrreducible (Z : Set X) := isIrreducible_singleton.closure
  have hrange : Set.range J.subschemeι = (Z : Set X) :=
    ReducedSubscheme.range_subschemeι_vanishingIdeal Z
  have hJs : J.support = Z := SetLike.coe_injective ((range_subschemeι J).symm.trans hrange)
  have : IrreducibleSpace J.subscheme := by
    have hR : IrreducibleSpace (Set.range J.subschemeι) :=
      Subtype.irreducibleSpace (hrange.symm ▸ hZ)
    exact J.subschemeι.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr hR
  have : IsReduced J.subscheme := ReducedSubscheme.isReduced_vanishingIdeal_subscheme Z
  have : IsIntegral J.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have : IsIntegral (pullback q J.subschemeι) := inferInstance
  have : IsIntegral I.subscheme := IsIntegral.of_isIso (J.comapIso q).inv
  have hyI : y ∈ I.support := by
    rw [show I.support = J.support.preimage q.continuous from support_comap J q, hJs]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨w, hw⟩ : y ∈ Set.range I.subschemeι := by
    rw [range_subschemeι]
    exact hyI
  let e := I.subschemeι (genericPoint I.subscheme)
  have he : e ⤳ y := hw ▸ (genericPoint_specializes w).map I.subschemeι.continuous
  have heI : e ∈ I.support := (range_subschemeι I).subset (Set.mem_range_self _)
  have heq : e = y := by
    by_contra hne
    have heη := eq_genericPoint_of_proper_generization hy he hne
    rw [show I.support = J.support.preimage q.continuous from support_comap J q, hJs] at heI
    have hs : q y ⤳ q e := specializes_iff_mem_closure.mpr heI
    rw [heη, map_genericPoint_eq q] at hs
    exact hx (hs.antisymm (genericPoint_specializes (q y))).eq
  have hsupp : I.support = ⟨closure {y}, isClosed_closure⟩ := by
    ext t
    constructor
    · intro ht
      obtain ⟨v, rfl⟩ : t ∈ Set.range I.subschemeι := by
        rw [range_subschemeι]
        exact ht
      exact specializes_iff_mem_closure.mp
        (heq ▸ (genericPoint_specializes v).map I.subschemeι.continuous)
    · intro ht
      exact (specializes_iff_mem_closure.mpr ht).mem_closed I.support.isClosed hyI
  exact (vanishingIdeal_support_of_isReduced I).symm.trans (congrArg vanishingIdeal hsupp)

end Langlands.AlgebraicGeometry.Picard.PrimeDivisor
