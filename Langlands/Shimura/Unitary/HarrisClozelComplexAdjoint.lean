import Langlands.Shimura.Unitary.HarrisClozelComplexCharacter
import Langlands.Automorphic.CuspidalConjugateTranspose

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.Archimedean.ComplexGenericLarge Langlands.Archimedean.ComplexStandardCentralCharacter
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open Langlands.Global.CMConjugation Langlands.Automorphic.CuspidalOperatorRealization
open scoped Classical TensorProduct

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F] {n : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}
local notation "CM" => Matrix (Fin n) (Fin n) ℂ

attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

/-- The complex-place Lie action in the two matrix coordinates. -/
def complexPairAction (S : OperatorRealization F n) (v : CP) :
    HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ S.Space :=
  (S.complexPlaceLieAction v).comp (lieEquiv n).symm.toLieHom

omit [IsTotallyComplex F] [IsCMField F] in
theorem complexPairAction_apply (S : OperatorRealization F n) (v : CP) (X : ℂ ⊗[ℝ] CM) :
    complexPairAction S v (lieEquiv n X) = S.complexPlaceLieAction v X := by
  rw [complexPairAction, LieHom.comp_apply, LieEquiv.coe_coe, LieEquiv.symm_apply_apply]

omit [IsTotallyComplex F] in
private theorem projection_conj (w : CP) (X : RealLieAlgebra F n) :
    complexPlaceLieProjection F n w (ArchimedeanLieTransport.realLieEquiv n (fieldConj F) X) =
      (complexPlaceLieProjection F n w X).map (starRingEnd ℂ) := by
  have h : ArchimedeanLieTransport.realLieEquiv n (fieldConj F) X = lieConj F n X := by
    apply (realLieAlgebraToMatrix F n).injective
    apply Matrix.ext
    intro i j
    rw [ArchimedeanLieTransport.realLieEquiv_entry, lieConj_apply]
    let y := realLieAlgebraToMatrix F n X i j
    simpa only [ArchimedeanGLTransport.mixedEquiv, RingEquiv.trans_apply,
      RingEquiv.apply_symm_apply, AdelicFunctoriality.infiniteComplexConj] using
      mixedSpace_infiniteComplexConj F ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm y)
  rw [h]
  rfl

private theorem inclusion_adjoint (v : CP) (X : CM) :
    ArchimedeanLieTransport.realLieEquiv n (fieldConj F)
        (realLieIota F n (complexPlaceLieInclusion F n v X)) =
      complexPlaceLieInclusion F n v (-star X) := by
  apply (realLiePlaceCoordinates F n).injective
  apply Prod.ext
  · funext w
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.1) w.2).elim
  · funext w
    change complexPlaceLieProjection F n w _ = complexPlaceLieProjection F n w _
    rw [projection_conj]
    change (-(complexPlaceLieProjection F n w (complexPlaceLieInclusion F n v X)).transpose).map
      (starRingEnd ℂ) = _
    rw [complexProjection_complexInclusion, complexProjection_complexInclusion]
    by_cases h : w = v
    · subst w
      rw [Pi.single_eq_same, Pi.single_eq_same]
      ext i j
      simp [Matrix.star_apply]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      ext i j
      simp

private theorem twist_one (X : CM) :
    twistHarris 1 (one_mul _) (lieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] X)) =
      lieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] (-star X)) := by
  rw [lieEquiv_tmul, lieEquiv_tmul, one_smul, one_smul]
  have h (Y : MatrixAlgebra n) : compactInvolution n Y () = 1 * star (Y ()) * 1 := by
    rw [one_mul, mul_one]
    exact signatureAdjoint_self_apply n _
  rw [twistHarris_complexification (compactInvolution n) (star_one _) h]
  apply congrArg complexification
  funext u
  change -(compactInvolution n (fun _ => X) ()) = _
  rw [h, one_mul, mul_one]

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}

private theorem intertwines_pair_of_real {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V) (J : V ≃ₗ[ℂ] V)
    (hJ : ∀ X : CM, ∀ x : V, J (D (lieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] X)) x) =
      D (lieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] (-star X))) (J x))
    (Y : HarrisUnitaryLieAlgebra n Bool) (x : V) :
    J (D Y x) = D (twistHarris 1 (one_mul _) Y) (J x) := by
  obtain ⟨Z, rfl⟩ := (lieEquiv n).surjective Y
  induction Z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul z X =>
    rw [show z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul, LinearMap.smul_apply]
    apply congrArg (z • ·)
    exact (hJ X x).trans (congrArg (fun a => D a (J x)) (twist_one X).symm)

omit [IsTotallyComplex F] [IsCMField F] [CompactSpace (AdeleQuotient F)] in
private theorem pair_generator (S : OperatorRealization F n) (v : CP) (X : CM) (y : S.Space) :
    complexPairAction S v (lieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] X)) y =
      S.envelopingAction (envelopingGenerator F n
        (complexify F n (complexPlaceLieInclusion F n v X))) y := by
  rw [complexPairAction_apply, OperatorRealization.complexPlaceLieAction_apply,
    complexPlaceComplexLieInclusion_tmul, complexify_apply]

omit [CompactSpace (AdeleQuotient F)] in
private theorem adjoint_generator (v : CP) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    envelopingConjugateTranspose F (r + 1) (envelopingGenerator F (r + 1)
      (complexify F (r + 1) (complexPlaceLieInclusion F (r + 1) v X))) =
      envelopingGenerator F (r + 1)
        (complexify F (r + 1) (complexPlaceLieInclusion F (r + 1) v (-star X))) := by
  rw [envelopingConjugateTranspose_generator, inclusion_adjoint]

set_option maxHeartbeats 6000000 in
/-- The complex Lie action of a conjugate self-dual cuspidal representation intertwines
with the inverse conjugate transpose twist at each place. -/
theorem complexPairAction_adjoint (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual) (v : CP) :
    ∃ J : S.Space ≃ₗ[ℂ] S.Space,
      ∀ Y x, J (complexPairAction S.realization v Y x) =
        complexPairAction S.realization v (twistHarris 1 (one_mul _) Y) (J x) := by
  obtain ⟨J, -, -, hJ⟩ := S.exists_conjugateTransposeEquiv hs
  refine ⟨J, intertwines_pair_of_real (complexPairAction S.realization v) J ?_⟩
  intro X y
  rw [pair_generator, pair_generator, hJ, adjoint_generator]

end Langlands.Shimura.HarrisClozel
