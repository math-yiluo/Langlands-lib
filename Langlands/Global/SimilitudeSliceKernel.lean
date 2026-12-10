import Langlands.Global.AdelicLeviFiniteVolume
import Langlands.Global.SimilitudeSliceWeilFibration
import Langlands.GroupScheme.AffinePointClosedImmersion

/-! # The adelic scheme kernels of the norm-multiplier slice maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)

local notation "G" => SchemeModel.groupScheme b σ
local notation "μ" => SchemeModel.multiplier b σ
local notation "Ai" => AdeleRing (𝓞 ℚ) ℚ
local notation "AiTest" =>
  Functor.obj (algSpec (CommRingCat.of ℚ)) (Opposite.op (CommAlgCat.of ℚ Ai))
local notation "QTest" =>
  Functor.obj (algSpec (CommRingCat.of ℚ)) (Opposite.op (CommAlgCat.of ℚ ℚ))

section Pullback

variable {H : GroupScheme (Spec (CommRingCat.of ℚ))} (f : SchemeModel.groupScheme b σ ⟶ H)
  (χ : AlgebraicCharacter ℚ H) (hχ : f ≫ χ = SchemeModel.multiplier b σ)

local notation "K" => GroupScheme.kernel f
local notation "ι" => GroupScheme.kernelι f
local notation "p" => σ.sliceMapOfCharacter b f χ hχ
local notation "e" => σ.characterNormOneSliceEquiv b
local notation "L" => MonoidHom.ker (MonoidHom.rangeRestrict (ContinuousMonoidHom.toMonoidHom p))

private theorem sliceMapOfCharacter_val (g : σ.SlicePoints) :
    ((p g : characterNormOne ℚ H χ) : AdelicGroupPoints ℚ H) =
      AdelicGroupPoints.map ℚ G H f (↑((e).symm g)) :=
  rfl

private theorem sliceMapOfCharacter_eq_one (x : L) : p x.val = 1 := by
  have hx : (p).toMonoidHom.rangeRestrict x.val = 1 := x.property
  exact congrArg Subtype.val hx

private def adelicKernelIntoCharacterNormOne :
    AdelicGroupPoints ℚ K →* characterNormOne ℚ G μ :=
  (AdelicGroupPoints.map ℚ K G ι).toMonoidHom.codRestrict _ (fun x => by
    change characterNorm ℚ G μ (AdelicGroupPoints.map ℚ K G ι x) = 1
    rw [← hχ, characterNorm_comp]
    have hx : AdelicGroupPoints.map ℚ G H f (AdelicGroupPoints.map ℚ K G ι x) = 1 :=
      (kernelPointsEquiv f AiTest x).property
    rw [hx]
    exact (characterNorm ℚ H χ).map_one)

set_option maxHeartbeats 1500000 in
private def adelicKernelToSlice : AdelicGroupPoints ℚ K →* L :=
  ((e).toMulEquiv.toMonoidHom.comp (σ.adelicKernelIntoCharacterNormOne b f χ hχ)).codRestrict _
    (fun x => by
      rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker]
      apply Subtype.ext
      change (↑(p ((e) (σ.adelicKernelIntoCharacterNormOne b f χ hχ x))) :
        AdelicGroupPoints ℚ H) = 1
      rw [σ.sliceMapOfCharacter_val b f χ hχ]
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact (kernelPointsEquiv f AiTest x).property)

variable [IsAffine H.X.left]

set_option maxHeartbeats 1500000 in
/-- The kernel of the slice map, including with codomain restricted to its image,
is the full adelic group of the scheme kernel, with its point topology. -/
def adelicKernelSliceEquiv : AdelicGroupPoints ℚ K ≃ₜ* L := by
  let := AdelicGroupPoints.kernel_isClosedImmersion ℚ f
  let := AdelicGroupPoints.kernel_isAffine ℚ f
  let i := σ.adelicKernelIntoCharacterNormOne b f χ hχ
  have hi : IsEmbedding i :=
    (GroupScheme.isEmbedding_affinePointsTarget K G (CommAlgCat.of ℚ Ai) ι).codRestrict _ _
  let q := σ.adelicKernelToSlice b f χ hχ
  have hq : IsEmbedding q := ((e).toHomeomorph.isEmbedding.comp hi).codRestrict _ _
  have hsurj : Function.Surjective q := by
    intro y
    let z := (e).symm y.val
    have hz : AdelicGroupPoints.map ℚ G H f z.val = 1 := by
      rw [← σ.sliceMapOfCharacter_val b f χ hχ]
      exact congrArg Subtype.val (σ.sliceMapOfCharacter_eq_one b f χ hχ y)
    let x := (kernelPointsEquiv f AiTest).symm ⟨z.val, hz⟩
    have hx : AdelicGroupPoints.map ℚ K G ι x = z.val :=
      congrArg Subtype.val ((kernelPointsEquiv f AiTest).apply_symm_apply ⟨z.val, hz⟩)
    exact ⟨x, Subtype.ext ((congrArg (e) (Subtype.ext hx)).trans ((e).apply_symm_apply y.val))⟩
  let m := MulEquiv.ofBijective q ⟨hq.injective, hsurj⟩
  exact { m, m.toEquiv.toHomeomorphOfIsInducing hq.isInducing with }

set_option maxHeartbeats 1500000 in
private theorem adelicKernelSliceEquiv_rational (x : RationalGroupPoints ℚ K) :
    (σ.adelicKernelSliceEquiv b f χ hχ (rational ℚ K x) : σ.SlicePoints) =
      σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b
        (GroupScheme.affinePointsTarget K ι (CommAlgCat.of ℚ ℚ) x)) := by
  change (e) (σ.adelicKernelIntoCharacterNormOne b f χ hχ (rational ℚ K x)) = _
  rw [← σ.characterNormOneSliceEquiv_rational b]
  apply congrArg (e)
  exact Subtype.ext ((DFunLike.congr_fun (rational_naturality ℚ K ι) x).symm)

set_option maxHeartbeats 1500000 in
/-- The principal points of the scheme kernel correspond exactly to the rational
slice subgroup restricted to the kernel of the slice homomorphism. -/
theorem map_rationalSubgroup_adelicKernelSliceEquiv :
    (rationalSubgroup ℚ K).map (σ.adelicKernelSliceEquiv b f χ hχ).toMonoidHom =
      σ.rationalSliceSubgroup.subgroupOf L := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (σ.adelicKernelSliceEquiv_rational b f χ hχ x).symm⟩
  · intro hy
    change (y : σ.SlicePoints) ∈ σ.rationalSliceSubgroup at hy
    obtain ⟨r, hr⟩ := hy
    obtain ⟨x, rfl⟩ := (σ.rationalGroupPointsEquiv b).surjective r
    have hc : p (σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b x)) = 1 := by
      rw [hr]
      exact σ.sliceMapOfCharacter_eq_one b f χ hχ y
    have hx : (G).affinePointsTarget f (CommAlgCat.of ℚ ℚ) x = 1 := by
      apply rational_injective ℚ H
      rw [(rational ℚ H).map_one]
      rw [σ.sliceMapOfCharacter_rational b f χ hχ] at hc
      exact congrArg Subtype.val hc
    let xK := (kernelPointsEquiv f QTest).symm ⟨x, hx⟩
    have hK : GroupScheme.affinePointsTarget K ι (CommAlgCat.of ℚ ℚ) xK = x :=
      congrArg Subtype.val ((kernelPointsEquiv f QTest).apply_symm_apply ⟨x, hx⟩)
    refine ⟨rational ℚ K xK, ⟨xK, rfl⟩, Subtype.ext ?_⟩
    change (σ.adelicKernelSliceEquiv b f χ hχ (rational ℚ K xK) : σ.SlicePoints) = y.val
    rw [σ.adelicKernelSliceEquiv_rational b f χ hχ, hK]
    exact hr

end Pullback

section SecondKind

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

/-- Full adelic points of the original norm-multiplier scheme kernel, identified
with the kernel used in slice Weil factorization. -/
def rationalNormMultiplierSliceKernelEquiv :
    AdelicGroupPoints ℚ (GroupScheme.kernel (σ.rationalNormMultiplierHom b hσ)) ≃ₜ*
      (σ.rationalNormMultiplierSliceMap b hσ).toMonoidHom.rangeRestrict.ker :=
  σ.adelicKernelSliceEquiv b (σ.rationalNormMultiplierHom b hσ)
    (σ.rationalNormMultiplierCharacter hσ) (σ.rationalNormMultiplierHom_comp_character b hσ)

/-- Full adelic points of the twisted norm-multiplier scheme kernel, identified
with the kernel used in slice Weil factorization. -/
def rationalTwistNormMultiplierSliceKernelEquiv (a : Bˣ) (ha : σ (a : B) = a) :
    AdelicGroupPoints ℚ (GroupScheme.kernel (σ.rationalTwistNormMultiplierHom b hσ a ha)) ≃ₜ*
      (σ.rationalTwistNormMultiplierSliceMap b hσ a ha).toMonoidHom.rangeRestrict.ker :=
  (σ.hermitianTwist a ha).adelicKernelSliceEquiv b (σ.rationalTwistNormMultiplierHom b hσ a ha)
    (σ.rationalNormMultiplierCharacter hσ)
    (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha)

theorem map_rationalSubgroup_rationalNormMultiplierSliceKernelEquiv :
    (rationalSubgroup ℚ (GroupScheme.kernel (σ.rationalNormMultiplierHom b hσ))).map
        (σ.rationalNormMultiplierSliceKernelEquiv b hσ).toMonoidHom =
      σ.rationalSliceSubgroup.subgroupOf
        (σ.rationalNormMultiplierSliceMap b hσ).toMonoidHom.rangeRestrict.ker :=
  σ.map_rationalSubgroup_adelicKernelSliceEquiv b (σ.rationalNormMultiplierHom b hσ)
    (σ.rationalNormMultiplierCharacter hσ) (σ.rationalNormMultiplierHom_comp_character b hσ)

theorem map_rationalSubgroup_rationalTwistNormMultiplierSliceKernelEquiv
    (a : Bˣ) (ha : σ (a : B) = a) :
    (rationalSubgroup ℚ (GroupScheme.kernel (σ.rationalTwistNormMultiplierHom b hσ a ha))).map
        (σ.rationalTwistNormMultiplierSliceKernelEquiv b hσ a ha).toMonoidHom =
      (σ.hermitianTwist a ha).rationalSliceSubgroup.subgroupOf
        (σ.rationalTwistNormMultiplierSliceMap b hσ a ha).toMonoidHom.rangeRestrict.ker :=
  (σ.hermitianTwist a ha).map_rationalSubgroup_adelicKernelSliceEquiv b
    (σ.rationalTwistNormMultiplierHom b hσ a ha) (σ.rationalNormMultiplierCharacter hσ)
    (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha)

end SecondKind

end Langlands.Shimura.AlgebraInvolution
