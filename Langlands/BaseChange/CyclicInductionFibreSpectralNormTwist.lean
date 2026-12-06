import Langlands.Automorphic.HeckeTwist.NormPowerArithmeticTransport
import Langlands.Automorphic.Unramified.WeakInductionNormTwist
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.LocalFactor.BrauerKernel.PlaceNorm

/-! # Arithmetic of simultaneous norm-power twists on a cyclic induction fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Automorphic Global Global.AdelicFunctoriality Langlands.Unramified
open CuspidalOperatorRealization Polynomial
open scoped NumberField

universe u uV uW

private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _

section ArithmeticTransport

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {r : ℕ}

private theorem twiceNormPowerTwist (T : CuspidalOperatorRealization K r) (s : ℂ) :
    (T.heckeDeterminantTwist (HeckeCharacter.normPower K s)).heckeDeterminantTwist
      (HeckeCharacter.normPower K (-s)) = T := by
  have hinv : HeckeCharacter.normPower K (-s) = (HeckeCharacter.normPower K s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← HeckeCharacter.normPower_add, neg_add_cancel, HeckeCharacter.normPower_zero]
  rw [hinv]
  obtain ⟨R, hirr, hcusp⟩ := T
  change CuspidalOperatorRealization.mk
    ((R.heckeDeterminantTwist _).heckeDeterminantTwist _) _ _ = ⟨R, hirr, hcusp⟩
  congr 1
  exact OperatorRealization.heckeDeterminantTwist_heckeDeterminantTwist_inv R _

/-- Simultaneous norm-power twists preserve and reflect arithmetic transport. -/
theorem isArithmeticTransport_normPower_iff (e : K ≃+* L)
    (S : CuspidalOperatorRealization K r) (T : CuspidalOperatorRealization L r) (s : ℂ) :
    IsoClass.IsArithmeticTransport e
      (S.heckeDeterminantTwist (HeckeCharacter.normPower K s)).isoClass
      (T.heckeDeterminantTwist (HeckeCharacter.normPower L s)).isoClass ↔
      IsoClass.IsArithmeticTransport e S.isoClass T.isoClass := by
  simp only [IsoClass.isArithmeticTransport_isoClass_iff]
  constructor
  · intro h
    have h' := h.heckeDeterminantTwist_normPower (-s)
    rwa [twiceNormPowerTwist S s, twiceNormPowerTwist T s] at h'
  · intro h
    exact h.heckeDeterminantTwist_normPower s

/-- Two norm-power twists with the same exponent are isomorphic exactly when
the original cuspidal realizations are isomorphic. -/
theorem isoClass_normPower_eq_iff (S T : CuspidalOperatorRealization K r) (s : ℂ) :
    (S.heckeDeterminantTwist (HeckeCharacter.normPower K s)).isoClass =
      (T.heckeDeterminantTwist (HeckeCharacter.normPower K s)).isoClass ↔
      S.isoClass = T.isoClass := by
  simpa only [IsoClass.isArithmeticTransport_refl_iff] using
    isArithmeticTransport_normPower_iff (RingEquiv.refl K) S T s

end ArithmeticTransport

section EulerPolynomials

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [CompactSpace (AdeleQuotient L)]

private theorem inducedEulerPolynomial_heckeDeterminantTwist_normPower
    {r : ℕ} {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{u, uW} T)
    (s : ℂ) (p : FinitePlace K)
    (he : ∀ w : FinitePlacesAbove L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (h : ∀ w : FinitePlacesAbove L p, w.1 ∉ P.spectralSystem.exceptional)
    (h' : ∀ w : FinitePlacesAbove L p, w.1 ∉
      (P.heckeDeterminantTwist (HeckeCharacter.normPower L s)).spectralSystem.exceptional) :
    (P.heckeDeterminantTwist (HeckeCharacter.normPower L s)).spectralSystem.inducedEulerPolynomial
      p h' = (P.spectralSystem.inducedEulerPolynomial p h).comp
        (C ((HeckeCharacter.normPower K s).finiteUniformizerValue p : ℂ) * X) := by
  classical
  let χ := HeckeCharacter.normPower K s
  have hn : χ.normComp (L := L) = HeckeCharacter.normPower L s :=
    LocalFactor.NonabelianBrauer.normComp_normPower s
  revert h'
  rw [← hn]
  intro h'
  simp only [SpectralSystem.inducedEulerPolynomial, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hu := Automorphic.Unramified.comp_ideleClassNorm_finiteUniformizerValue χ p w (he w)
    (HeckeCharacter.normPower_isUnramifiedAt K s p)
  change (χ.normComp (L := L)).finiteUniformizerValue w.1 =
    χ.finiteUniformizerValue p ^ w.1.asIdeal.inertiaDeg (𝓞 K) at hu
  rw [P.heckeDeterminantTwist_eulerPolynomial _ w.1 (h' w), hu]
  simp only [Polynomial.comp_assoc, pow_comp, X_comp, mul_comp, C_comp, Units.val_pow_eq_pow_val,
    map_pow, mul_pow, χ]

end EulerPolynomials

set_option maxHeartbeats 1500000 in
/-- The spectral fibre data for simultaneous norm-power twists on the supplied
cuspidal presentations. The twists preserve and reflect arithmetic transport,
preserve the cofinite equality of upper induced Euler polynomials, and preserve
arithmetic weak induction for the two presented spectral systems. -/
def CyclicInductionFibreSpectralNormTwistStatement : Prop :=
  (∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (e : K ≃+* L) (r : ℕ) (S : CuspidalOperatorRealization K r)
    (T : CuspidalOperatorRealization L r) (s : ℂ),
    IsoClass.IsArithmeticTransport e
      (S.heckeDeterminantTwist (HeckeCharacter.normPower K s)).isoClass
      (T.heckeDeterminantTwist (HeckeCharacter.normPower L s)).isoClass ↔
      IsoClass.IsArithmeticTransport e S.isoClass T.isoClass) ∧
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (r : ℕ) (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T)
    (s : ℂ),
    let ξ := HeckeCharacter.normPower L s
    let χ := HeckeCharacter.normPower K s
    let P' := P.heckeDeterminantTwist ξ
    (∀ (U : CuspidalOperatorRealization L r) (Q : CuspidalSpectralPresentation.{u, uW} U),
      (∀ᶠ p : FinitePlace K in Filter.cofinite,
        ∃ (h : ∀ w : FinitePlacesAbove L p, w.1 ∉ P.spectralSystem.exceptional)
          (h' : ∀ w : FinitePlacesAbove L p, w.1 ∉ Q.spectralSystem.exceptional),
          P.spectralSystem.inducedEulerPolynomial p h =
            Q.spectralSystem.inducedEulerPolynomial p h') →
      let Q' := Q.heckeDeterminantTwist ξ
      ∀ᶠ p : FinitePlace K in Filter.cofinite,
        ∃ (h : ∀ w : FinitePlacesAbove L p, w.1 ∉ P'.spectralSystem.exceptional)
          (h' : ∀ w : FinitePlacesAbove L p, w.1 ∉ Q'.spectralSystem.exceptional),
          P'.spectralSystem.inducedEulerPolynomial p h =
            Q'.spectralSystem.inducedEulerPolynomial p h') ∧
    ∀ (n : ℕ) (S : CuspidalOperatorRealization K n)
      (D : CuspidalSpectralPresentation.{u, uV} S),
      D.spectralSystem.IsArithmeticWeakInductionOf P.spectralSystem →
      (D.heckeDeterminantTwist χ).spectralSystem.IsArithmeticWeakInductionOf P'.spectralSystem

set_option maxHeartbeats 2500000 in
theorem cyclicInductionFibreSpectralNormTwist :
    CyclicInductionFibreSpectralNormTwistStatement.{u, uV, uW} := by
  refine ⟨fun K L _ _ _ _ _ _ e r S T s => isArithmeticTransport_normPower_iff e S T s, ?_⟩
  intro K L _ _ _ _ _ _ _ r T P s ξ χ P'
  constructor
  · intro U Q heuler Q'
    filter_upwards [heuler, eventually_ramificationIdx_eq_one K L,
      SpectralSystem.eventually_avoidsAbove (F := K) P'.spectralSystem.exceptional,
      SpectralSystem.eventually_avoidsAbove (F := K) Q'.spectralSystem.exceptional] with
      p hp he hP' hQ'
    obtain ⟨hP, hQ, hPQ⟩ := hp
    refine ⟨hP', hQ', ?_⟩
    rw [inducedEulerPolynomial_heckeDeterminantTwist_normPower P s p (fun w => he w.1 w.2)
        hP hP',
      inducedEulerPolynomial_heckeDeterminantTwist_normPower Q s p (fun w => he w.1 w.2) hQ hQ',
      hPQ]
  · intro n S D hind
    let D' := D.heckeDeterminantTwist χ
    refine ⟨hind.1, ?_⟩
    filter_upwards [hind.2, D'.spectralSystem.exceptional.eventually_cofinite_notMem,
      SpectralSystem.eventually_avoidsAbove (F := K) P'.spectralSystem.exceptional] with
      p hp hD' hP'
    obtain ⟨hD, hP, he, hDP⟩ := hp
    refine ⟨hD', hP', he, ?_⟩
    rw [D.heckeDeterminantTwist_eulerPolynomial χ p hD',
      inducedEulerPolynomial_heckeDeterminantTwist_normPower P s p he hP hP', hDP]

end Langlands.BaseChange
