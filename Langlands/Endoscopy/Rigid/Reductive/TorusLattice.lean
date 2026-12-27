import Langlands.Endoscopy.Rigid.ReductiveLatticeMap
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof

/-! # Comparing the torus and reductive lattice quotients

The comparison on cocharacters induces an isomorphism whenever it is bijective
on the quotient group and surjective on the group before dividing by the centre.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.ReductiveLattice

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The comparison along the identity is the whole-torus identification. -/
theorem torusFundamentalMap_id (hS : IsTorus S.toGrp) :
    torusFundamentalMap F K S hS S.toGrp hS.isConnectedReductive_of_fieldSplitting (𝟙 _) =
      torusToFundamental F K S hS := by
  let h := hS.isConnectedReductive_of_fieldSplitting
  let a := chosenChoice F S.toGrp h
  have he := ((algebraicFundamentalGroupFunctor F K).1 S.toGrp h a a).trans
    ((algebraicFundamentalGroupComparison F K S.toGrp h).2.1 a)
  apply Representation.IntertwiningMap.ext
  exact LinearMap.ext fun x => LinearMap.congr_fun he (torusToFundamental F K S hS x)

variable {T : TorusObject F} {X : ReductiveObject F} (hT : T.IsValid K) (hX : X.IsValid K)
  {f : T.S.toGrp ⟶ X.G} {b : T.Sbar.toGrp ⟶ X.Gbar}
  (sq : CommGroupScheme.groupHom T.q ≫ b = f ≫ X.q)

local notation "A" => (torusFundamentalMap F K T.S hT.isTorus X.G hX.reductive f)
local notation "B" => (torusFundamentalMap F K T.Sbar hT.isTorus_bar X.Gbar hX.reductive_bar b)

include sq in
/-- Surjectivity before dividing by the centre lifts every augmentation generator. -/
theorem augmentation_map_eq (ha : Function.Surjective A) :
    (augmentationImage T.q).map (B).toLinearMap = augmentationImageRed hX := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (augmentation_le_comap hT hX sq)) ?_
  rw [augmentationImageRed, Submodule.span_le]
  rintro _ ⟨σ, m, rfl⟩
  obtain ⟨x, rfl⟩ := ha m
  refine ⟨torusAction F K T.Sbar σ (latticeMap T.q x) - latticeMap T.q x,
    Submodule.subset_span ⟨σ, x, rfl⟩, ?_⟩
  change B (_ - _) = _
  rw [map_sub, (B).isIntertwining, fromTorusLattice_square hT hX sq]
  rfl

theorem fromTorus_injective (ha : Function.Surjective A) (hb : Function.Injective B) :
    Function.Injective (fromTorus hT hX sq) := by
  have hi : Function.Injective (fromTorusQuotient hT hX sq) := by
    rw [← LinearMap.ker_eq_bot, fromTorusQuotient, Submodule.ker_mapQ,
      ← augmentation_map_eq hT hX sq ha, Submodule.comap_map_eq_of_injective hb,
      Submodule.mkQ_map_self]
  exact fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))

/-- Lift generators through the equivariant bijection. The level killing the target
norm also splits the source torus, so Fact 4.1 gives torsion in the source. -/
theorem fromTorus_surjective (hb : Function.Bijective B) :
    Function.Surjective (fromTorus hT hX sq) := by
  have hr : YbarPlusTorRed hX ≤ (Submodule.torsion ℤ (YbarPlus (K := K) T.q)).map
      (fromTorusQuotient hT hX sq) := by
    rw [YbarPlusTorRed, Submodule.span_le]
    rintro _ ⟨m, ⟨i, hi, hm⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hb.2 m
    have ht (σ : K ≃ₐ[F] K) (hσ : σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)))
        (y : Ylat F K T.Sbar) : torusAction F K T.Sbar σ y = y := by
      apply hb.1
      rw [(B).isIntertwining, hi σ hσ]
    refine ⟨YbarPlus.mk T.q x, (ybarPlusTorNorm F K T hT i ht).2 x ?_, rfl⟩
    apply hb.1
    simp only [map_sum, (B).isIntertwining, map_zero]
    exact hm
  intro y
  obtain ⟨x, hx, he⟩ := hr y.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

/-- Identification of the two torsion quotients via the cocharacter comparison. -/
def fromTorusEquiv (ha : Function.Surjective A) (hb : Function.Bijective B) :
    YbarPlusTor (K := K) T.q ≃ₗ[ℤ] YbarPlusTorRed hX :=
  LinearEquiv.ofBijective (fromTorus hT hX sq)
    ⟨fromTorus_injective hT hX sq ha hb.1, fromTorus_surjective hT hX sq hb⟩

theorem fromTorusEquiv_val (ha : Function.Surjective A) (hb : Function.Bijective B)
    (y : YbarPlusTor (K := K) T.q) (x : Ylat F K T.Sbar) (hx : YbarPlus.mk T.q x = y.val) :
    (fromTorusEquiv hT hX sq ha hb y).val = Submodule.Quotient.mk (B x) :=
  fromTorus_val hT hX sq y x hx

end Langlands.Endoscopy.Rigid.ReductiveLattice
