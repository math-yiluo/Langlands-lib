import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Covering.CentralCoverSelectedBruhatTest
import Langlands.Global.AdelicCuspidalTestAlgebra

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Polynomial Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints

universe u v

section Translation

variable {n : ℕ} {E : Type v} [Group E] (D : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → E → ℂ)
  (P : (Fin n → ℂ) → ℂ[X]) (t : E)

/-- A bounded-degree translation equation with entire coefficients continues
from any nonempty open patch of the scalar meromorphic domain. -/
def CoverContinuedTranslationStatement : Prop :=
  IsOpen D → Dense D → (∀ e, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => f s e) D) →
  IsEntirePolynomialFamily P → (∃ B : ℕ, ∀ s, (P s).natDegree < B) →
  ∀ W : Set (Fin n → ℂ), IsOpen W → W.Nonempty →
    (∀ s ∈ W ∩ D, aeval (leftTranslationEnd t) (P s) (f s) = 0) →
    ∀ s ∈ D, aeval (leftTranslationEnd t) (P s) (f s) = 0

private theorem polynomialCoeff_meromorphic (hDo : IsOpen D) (hDd : Dense D)
    (hP : IsEntirePolynomialFamily P) (i : ℕ) :
    IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => (P s).coeff i) D := by
  have h : IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => (P s).coeff i) D :=
    isHolomorphicOn_iff_differentiableOn_scalar.mpr (hP i).differentiableOn
  have h1 : DifferentiableOn ℂ (fun _ : Fin n → ℂ => (1 : ℂ)) univ := differentiableOn_const 1
  exact ⟨hDo, hDd, h, fun x => ⟨univ, isOpen_univ, isConnected_univ, mem_univ x, fun _ => 1,
    fun s => (P s).coeff i, h1.mdifferentiableOn, ⟨x, mem_univ x, one_ne_zero⟩,
    isHolomorphicOn_iff_differentiableOn_scalar.mpr (hP i).differentiableOn, fun _ _ => one_smul _ _⟩⟩

set_option maxHeartbeats 1300000 in
theorem coverContinuedTranslation : CoverContinuedTranslationStatement D f P t := by
  intro hDo hDd hf hP hB W hWo hWne hreg s hs
  obtain ⟨B, hB⟩ := hB
  funext e
  let r (z : Fin n → ℂ) := aeval (leftTranslationEnd t) (P z) (f z) e
  have hterm (i : ℕ) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ)
      ((fun z => (P z).coeff i) * fun z => f z (t ^ i * e)) D := by
    have h := (polynomialCoeff_meromorphic D P hDo hDd hP i).mul (hf (t ^ i * e))
    rwa [inter_self] at h
  have hm : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) r D := by
    refine (IsMeromorphicOn.sum (Finset.range B) hDo hDd (fun i _ => hterm i)).congr_domain fun z _ => ?_
    simp only [r, aeval_leftTranslationEnd_apply t (P z) (hB z), Finset.sum_apply, Pi.mul_apply]
  have hz : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (0 : (Fin n → ℂ) → ℂ) D :=
    isMeromorphicOn_zero_of_isOpen_dense hDo hDd
  exact hm.eqOn_of_eqOn_open hz hWo hWne (fun z hz => congrFun (hreg z ⟨hz.1, hz.2.1⟩) e) ⟨hs, hs⟩

end Translation

section Selected

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (w : normalizerPoints fam.i)
  (data : CompetingWeylExponents fam I J (QuotientGroup.mk w)) (m : Fin data.size → ℕ)

/-- The selected translation polynomial has constant degree in its parameter. -/
theorem coverSelectedTestPolynomial_natDegree (lam : ComplexCharacterParameter F (fam.P I))
    (a : RealCharacterDual F (fam.P J)) :
    (coverSelectedTestPolynomial w data m lam a).natDegree = ∑ i, (m i + 1) :=
  natDegree_prod_X_sub_C_pow _ _ _

/-- The affine exponent labels give entire coefficients of the polynomial in a linear chart. -/
theorem coverSelectedTestPolynomial_entire {n : ℕ}
    (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (fam.P I)) (a : RealCharacterDual F (fam.P J)) :
    IsEntirePolynomialFamily (fun x => coverSelectedTestPolynomial w data m (e x) a) := by
  refine IsEntirePolynomialFamily.prod _ fun i _ => (IsEntirePolynomialFamily.X_sub_C ?_).pow _
  let L := ((complexParameterPairing F (fam.P J)).flip a).comp ((data.linear i).comp e)
  change Differentiable ℂ (fun x : Fin n → ℂ => Complex.exp
    (complexParameterPairing F (fam.P J) (data.label i (e x)) a))
  have hL : Differentiable ℂ (fun x => L x) := L.toContinuousLinearMap.differentiable
  have h : Differentiable ℂ (fun x => L x + complexParameterPairing F (fam.P J) (data.offset i) a) :=
    hL.add (differentiable_const _)
  simpa only [CompetingWeylExponents.label, map_add, LinearMap.add_apply, L, LinearMap.comp_apply,
    LinearMap.flip_apply] using h.cexp

end Selected

end Langlands.Covering.CentralCover
