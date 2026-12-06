import Langlands.Automorphic.Unramified.CyclicWeakInductionGammaFromEquations
import Langlands.Automorphic.Unramified.WeakInductionOrbitRestriction
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationProof

/-! # Local gamma orders for a pair of cuspidal cyclic weak inductions -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.CuspidalPairFunctionalEquation
open Langlands.Global.FunctionalEquationComparison Langlands.Global.HeckeFunctionalEquation
open CuspidalOperatorRealization
open scoped NumberField Classical

section Setup

variable {K : Type uF} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- Form the standard twist setup for two supplied presentations by choosing
cuspidal contragredients and their presentations. -/
abbrev standardCuspidalPairSetupOfPresentations {r t : ℕ}
    {S : CuspidalOperatorRealization K r} {T : CuspidalOperatorRealization K t}
    (P : CuspidalSpectralPresentation.{uF, uV} S)
    (Q : CuspidalSpectralPresentation.{uF, uV} T)
    (hP : HasIrreducibleAdmissibleComponents P) (hQ : HasIrreducibleAdmissibleComponents Q) :
    AutomorphicTwistSetup.{uF, uV} (standardGlobalAdditiveCharacter K) r t :=
  let Sd := cuspidalContragredientExistence K r S
  let Td := cuspidalContragredientExistence K t T
  let Pd := exists_irreducibleCuspidalPresentation.{uF, uV} r Sd.choose
  let Qd := exists_irreducibleCuspidalPresentation.{uF, uV} t Td.choose
  standardCuspidalPairTwistSetup Sd.choose_spec Td.choose_spec P Q Pd.choose Qd.choose
    hP hQ Pd.choose_spec Qd.choose_spec

end Setup

/-- The local gamma order of two cyclic weak inductions is the sum of the
orders for the upper pair as the place varies above the lower place and the
second upper source runs through its Galois conjugates. -/
def CyclicWeakInductionPairGammaOrderStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E), (∀ g : E ≃ₐ[F] E, g ∈ Subgroup.zpowers σ) →
    ∀ {r t m n : ℕ}
      (S : CuspidalOperatorRealization F r) (S' : CuspidalOperatorRealization F t)
      (T : CuspidalOperatorRealization E m) (T' : CuspidalOperatorRealization E n)
      (U : Fin (Module.finrank F E) → CuspidalOperatorRealization E n)
      (P : CuspidalSpectralPresentation.{uF, uV} S)
      (P' : CuspidalSpectralPresentation.{uF, uV} S')
      (Q : CuspidalSpectralPresentation.{uE, uW} T)
      (R : ∀ i, CuspidalSpectralPresentation.{uE, uW} (U i))
      (hP : HasIrreducibleAdmissibleComponents P) (hP' : HasIrreducibleAdmissibleComponents P')
      (hQ : HasIrreducibleAdmissibleComponents Q) (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)),
      (∀ i : Fin (Module.finrank F E), T'.isoClass.IsGaloisConjugate (σ ^ (i : ℕ)) (U i).isoClass) →
      S.isoClass.IsWeakInductionOf.{uF, uE, uV, uW} T.isoClass →
      S'.isoClass.IsWeakInductionOf.{uF, uE, uV, uW} T'.isoClass →
      let D := standardCuspidalPairSetupOfPresentations P P' hP hP'
      let A := fun i => standardCuspidalPairSetupOfPresentations Q (R i) hQ (hR i)
      ∀ (v : FinitePlace F) (z : ℂ),
        meromorphicOrderAt (D.localFactors 1 (.inr v)).gamma z =
          ∑ w : FinitePlacesAbove E v, ∑ i : Fin (Module.finrank F E),
            meromorphicOrderAt ((A i).localFactors 1 (.inr w.1)).gamma z

set_option maxHeartbeats 1500000 in
theorem cyclicWeakInductionPairGammaOrder :
    CyclicWeakInductionPairGammaOrderStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ σ hgen r t m n S S' T T' U P P' Q R hP hP' hQ hR
    hConj hWeak hWeak' D A v z
  let Td := (cuspidalContragredientExistence E m T).choose
  let T'd := (cuspidalContragredientExistence E n T').choose
  let Qd := (exists_irreducibleCuspidalPresentation.{uE, uW} m Td).choose
  let Ud := fun i => (A i).Td'
  have hConjd (i : Fin (Module.finrank F E)) :
      T'd.isoClass.IsGaloisConjugate (σ ^ (i : ℕ)) (Ud i).isoClass :=
    IsoClass.isGaloisConjugate_contragredient _ (hConj i)
      (cuspidalContragredientExistence E n T').choose_spec (A i).hTd'
  have hWeakd : D.Td.isoClass.IsWeakInductionOf.{uF, uE, uV, uW} Td.isoClass :=
    (IsoClass.isWeakInductionOf_isoClass_iff D.Td Td).mpr
      ⟨D.Pd, Qd, weakInductionContragredient F E S D.Td T Td D.Pd Qd D.hTd
        (cuspidalContragredientExistence E m T).choose_spec hWeak⟩
  let T'dPres := (exists_irreducibleCuspidalPresentation.{uE, uW} n T'd).choose
  have hWeak'd : D.Td'.isoClass.IsWeakInductionOf.{uF, uE, uV, uW} T'd.isoClass :=
    (IsoClass.isWeakInductionOf_isoClass_iff D.Td' T'd).mpr
      ⟨D.Pd', T'dPres, weakInductionContragredient F E S' D.Td' T' T'd D.Pd' T'dPres D.hTd'
        (cuspidalContragredientExistence E n T').choose_spec hWeak'⟩
  have hForward := weakInductionOrbitPairEulerValues weakInductionOrbitBaseChange F E σ hgen
    S S' T T' U P P' Q R hConj hWeak hWeak'
  have hReflected := weakInductionOrbitPairEulerValues weakInductionOrbitBaseChange F E σ hgen
    D.Td D.Td' Td T'd Ud D.Pd D.Pd' Qd (fun i => (A i).Pd') hConjd hWeakd hWeak'd
  have hMatch : CofiniteSphericalPairMatching D A := by
    filter_upwards [hForward, hReflected, eventually_ramificationIdx_eq_one F E] with p hf hd hp
    obtain ⟨hfP, hfP', hfQ, hfR, hf⟩ := hf
    obtain ⟨hdP, hdP', hdQ, hdR, hd⟩ := hd
    have hD : D.SphericalAt p := ⟨hfP, hfP', hdP, hdP'⟩
    have hA (i : Fin (Module.finrank F E)) (q : FinitePlacesAbove E p) : (A i).SphericalAt q.1 :=
      ⟨hfQ q, hfR i q, hdQ q, hdR i q⟩
    refine ⟨hD, hA, fun q => hp q.1 q.2, fun s => ⟨?_, ?_⟩⟩
    · rw [(spherical_factors_one D p hD s).1, (numberFieldProductFactors_finite _ p s).1]
      simp_rw [fun w i => (spherical_factors_one (A i) w.1 (hA i w) s).1]
      exact hf s
    · rw [(spherical_factors_one D p hD s).2, (numberFieldProductFactors_finite _ p s).2.1]
      simp_rw [fun w i => (spherical_factors_one (A i) w.1 (hA i w) s).2]
      exact hd s
  exact normTwistedPairGammaOrder F E (Fin (Module.finrank F E)) D A
    (D.hasEngineInputs_of_globalEquation cuspidalPairGlobalFunctionalEquation
      (CuspidalWhittaker.exists_adelicCharacter_ne_one F) (standardGlobalAdditiveCharacter_diagonal F))
    (fun i => (A i).hasEngineInputs_of_globalEquation cuspidalPairGlobalFunctionalEquation
      (CuspidalWhittaker.exists_adelicCharacter_ne_one E) (standardGlobalAdditiveCharacter_diagonal E))
    hMatch v z

end Langlands.Automorphic.Unramified
