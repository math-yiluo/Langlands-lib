import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.Automorphic.Unramified.WeakInductionOrbitRestriction

/-! # Galois invariance of the induced Euler polynomial of a cuspidal presentation -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Unramified Global Global.AdelicFunctoriality FiniteAdelicGL
open CuspidalOperatorRealization
open scoped NumberField

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient E)] {r : ℕ}
  {T T' : CuspidalOperatorRealization E r}

/-- Galois-conjugate cuspidal classes have equal induced Euler polynomials at every
finite place where both induced systems are defined. -/
def InducedEulerGaloisInvarianceStatement : Prop :=
  ∀ (P : CuspidalSpectralPresentation.{uE, uV} T)
    (Q : CuspidalSpectralPresentation.{uE, uW} T') (σ : E ≃ₐ[F] E),
    T.isoClass.IsGaloisConjugate σ T'.isoClass →
    ∀ (v : FinitePlace F)
      (h : ∀ w : FinitePlacesAbove E v, w.1 ∉ P.spectralSystem.exceptional)
      (h' : ∀ w : FinitePlacesAbove E v, w.1 ∉ Q.spectralSystem.exceptional),
      P.spectralSystem.inducedEulerPolynomial v h =
        Q.spectralSystem.inducedEulerPolynomial v h'

/-- Pullback by an automorphism permutes the actual places above a fixed base place. -/
private def placeOrbitEquiv (σ : E ≃ₐ[F] E) (v : FinitePlace F) :
    FinitePlacesAbove E v ≃ FinitePlacesAbove E v where
  toFun w := placeOrbit w σ
  invFun w := placeOrbit w σ.symm
  left_inv w := by
    apply Subtype.ext
    change finitePlaceEquiv σ.toRingEquiv.symm (finitePlaceEquiv σ.toRingEquiv w.1) = w.1
    rw [arithmeticPlace_inverse, Equiv.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    change finitePlaceEquiv σ.toRingEquiv (finitePlaceEquiv σ.toRingEquiv.symm w.1) = w.1
    rw [arithmeticPlace_inverse, Equiv.apply_symm_apply]

theorem inducedEulerGaloisInvariance :
    InducedEulerGaloisInvarianceStatement.{uF, uE, uV, uW} (F := F) (T := T) (T' := T') := by
  intro P Q σ hσ v h h'
  classical
  let e := placeOrbitEquiv σ v
  let Pσ := P.arithmeticComap σ.toRingEquiv.symm
  have hPσ : ∀ w : FinitePlacesAbove E v, w.1 ∉ Pσ.spectralSystem.exceptional := by
    intro w hw
    change w.1 ∈ transportExceptional σ.toRingEquiv P.spectralSystem.exceptional at hw
    apply h (e w)
    change finitePlaceEquiv σ.toRingEquiv w.1 ∈ P.spectralSystem.exceptional
    simpa only [transportExceptional, Finset.mem_map_equiv, Equiv.symm_symm] using hw
  have hclass : (T.arithmeticComap σ.toRingEquiv.symm).isoClass = T'.isoClass :=
    (IsoClass.isGaloisConjugate_iff σ T.isoClass T'.isoClass).mp hσ |>.symm
  have hs : IsoClass.HasSpectralSystem.{uE, uV} T'.isoClass Pσ.spectralSystem :=
    ⟨T.arithmeticComap σ.toRingEquiv.symm, Pσ, hclass, rfl⟩
  have ht : IsoClass.HasSpectralSystem.{uE, uW} T'.isoClass Q.spectralSystem :=
    ⟨_, Q, rfl, rfl⟩
  calc
    P.spectralSystem.inducedEulerPolynomial v h =
        ∏ w : FinitePlacesAbove E v, (P.spectralSystem.eulerPolynomial (e w).1 (h (e w))).comp
          (Polynomial.X ^ (e w).1.asIdeal.inertiaDeg (𝓞 F)) :=
      (e.prod_comp fun w =>
        (P.spectralSystem.eulerPolynomial w.1 (h w)).comp
          (Polynomial.X ^ w.1.asIdeal.inertiaDeg (𝓞 F))).symm
    _ = Pσ.spectralSystem.inducedEulerPolynomial v hPσ := by
      refine Finset.prod_congr rfl fun w _ => ?_
      have hdegree : (e w).1.asIdeal.inertiaDeg (𝓞 F) = w.1.asIdeal.inertiaDeg (𝓞 F) :=
        HeckeCharacter.inertiaDeg_finitePlaceEquiv_algEquiv σ v w.1
      rw [hdegree]
      rfl
    _ = Q.spectralSystem.inducedEulerPolynomial v h' :=
      SpectralSystem.inducedEulerPolynomial_congr v hPσ h' fun w =>
        congrArg Eigenvalues.eulerPolynomial (hs.eigenvalues_eq ht w.1 (hPσ w) (h' w))

/-- The two induced systems of Galois-conjugate cuspidal classes are defined and
agree above a cofinite set of base places. -/
theorem eventually_inducedEulerPolynomial_eq_of_isGaloisConjugate
    (P : CuspidalSpectralPresentation.{uE, uV} T)
    (Q : CuspidalSpectralPresentation.{uE, uW} T') (σ : E ≃ₐ[F] E)
    (hσ : T.isoClass.IsGaloisConjugate σ T'.isoClass) :
    ∀ᶠ v : FinitePlace F in Filter.cofinite,
      ∃ (h : ∀ w : FinitePlacesAbove E v, w.1 ∉ P.spectralSystem.exceptional)
        (h' : ∀ w : FinitePlacesAbove E v, w.1 ∉ Q.spectralSystem.exceptional),
        P.spectralSystem.inducedEulerPolynomial v h =
          Q.spectralSystem.inducedEulerPolynomial v h' := by
  filter_upwards [SpectralSystem.eventually_avoidsAbove (F := F) P.spectralSystem.exceptional,
    SpectralSystem.eventually_avoidsAbove (F := F) Q.spectralSystem.exceptional] with v h h'
  exact ⟨h, h', inducedEulerGaloisInvariance P Q σ hσ v h h'⟩

end Langlands.Automorphic.Unramified
