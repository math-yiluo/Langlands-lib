import Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm
import Langlands.Correspondence.Laumon.CurveFixedPoints

/-!
# Local terms of a curve automorphism, from the lengths of the fixed scheme

`CurveAutomorphismGraphLocalTermStatement` implies `CurveAutomorphismLocalTermStatement`: the
local geometry of `Langlands.Correspondence.Laumon.CurveFixedPoints` gives the finiteness, the
uniformizer formula and the image of the fixed locus, and identifies the length of each local
ring of an open and closed part of the fixed locus with the fixed-point multiplicity.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- `CurveAutomorphismGraphLocalTermStatement` implies `CurveAutomorphismLocalTermStatement`. -/
theorem curveAutomorphismLocalTermReduction :
    CurveAutomorphismLocalTermReductionStatement.{u} := by
  intro hP ℓ _ k _ _ _ _ C _ _ _ σ hσ
  have hs : σ.hom.left ≫ C.hom = C.hom := Over.w σ.hom
  have hs1 := left_ne_id_of_ne_id hσ
  refine ⟨finite_setOf_fixedPointMultiplicity_ne_zero σ.hom hσ,
    fun x hx ↦ fixedPointMultiplicity_ne_top C.hom σ.hom.left hs hs1 hx,
    fun x hx hxc t ht ↦ fixedPointMultiplicity_eq_length C.hom σ.hom.left hs hx hxc t ht,
    fun F ↦ ⟨fun x ↦ mem_range_iff_fixedPointMultiplicity_ne_zero σ.hom F.ι F.w F.isLimit x,
      ?_⟩⟩
  intro B _ _ j _ _
  rw [hP ℓ k C σ hσ F B j]
  have : IsClosedImmersion F.ι.left :=
    isClosedImmersion_left_of_isLimit (X := C) (Y := C) (f := 𝟙 C) (g := σ.hom) F.ι F.w F.isLimit
  have hinj : Function.Injective (j ≫ F.ι).left.base := by
    rw [Over.comp_left]
    exact (j.left ≫ F.ι.left).isClosedEmbedding.injective
  rw [finsum_mem_range hinj]
  refine congrArg Nat.cast (finsum_congr fun b ↦ ?_)
  rw [@length_stalk_eq_fixedPointMultiplicity _ _ σ.hom _ F.ι F.w F.isLimit this _ j.left _ b]
  rfl

end Langlands.Henniart.Laumon
