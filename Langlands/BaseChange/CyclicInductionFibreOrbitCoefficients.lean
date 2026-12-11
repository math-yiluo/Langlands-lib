import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberProof
import Langlands.Automorphic.Unramified.InducedEulerGaloisInvariance
import Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportReductionProof

import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.BaseChange.CyclicInductionFibreLocalTransport
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Character.TransportProof
/-! # Equal coefficients on an induced Euler fibre -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalOperatorRealization (IsoClass)

universe uI uX

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [CompactSpace (AdeleQuotient L)] {r : ℕ}

/-- Two cuspidal presentations have the same induced Euler polynomial at
almost all base places. -/
abbrev SameInducedEulerPolynomials
    {R S : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{0, 0} R) (Q : CuspidalSpectralPresentation.{0, 0} S) : Prop :=
  ∀ᶠ p : FinitePlace K in Filter.cofinite,
    ∃ (h : ∀ w : FinitePlacesAbove L p, w.1 ∉ P.spectralSystem.exceptional)
      (h' : ∀ w : FinitePlacesAbove L p, w.1 ∉ Q.spectralSystem.exceptional),
      P.spectralSystem.inducedEulerPolynomial p h = Q.spectralSystem.inducedEulerPolynomial p h'

variable (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{0, 0} T)
  (hP : HasIrreducibleAdmissibleComponents P)

set_option maxHeartbeats 1300000 in
/-- An induced Euler fibre with distinct cuspidal classes has only
finitely many terms. If its total coefficient is nonzero and the test
traces are constant on the Galois orbit, the same sums are obtained on
the entire orbit with a common nonzero coefficient. -/
def CyclicInductionFibreOrbitCoefficientsStatement
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [CompactSpace (AdeleQuotient L)] {r : ℕ} (T : CuspidalOperatorRealization L r)
    (P : CuspidalSpectralPresentation.{0, 0} T) (hP : HasIrreducibleAdmissibleComponents P) : Prop :=
  ∀ [Finite (L ≃ₐ[K] L)] (X : Type uX)
    (trace : ∀ {U : CuspidalOperatorRealization L r} (Q : CuspidalSpectralPresentation.{0, 0} U),
      HasIrreducibleAdmissibleComponents Q → X → ℂ),
    (∀ (U : CuspidalOperatorRealization L r) (Q : CuspidalSpectralPresentation.{0, 0} U)
      (hQ : HasIrreducibleAdmissibleComponents Q) (s : L ≃ₐ[K] L),
      T.isoClass.IsGaloisConjugate s U.isoClass → trace Q hQ = trace P hP) →
  ∀ (I : Type uI) (ρ : I → CuspidalOperatorRealization L r)
    (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (ρ i))
    (hQ : ∀ i, HasIrreducibleAdmissibleComponents (Q i)) (a : I → ℂ),
    Function.Injective (fun i => (ρ i).isoClass) →
    (∀ i, SameInducedEulerPolynomials (K := K) P (Q i)) →
    (∑' i, a i) ≠ 0 →
  ∃ (J : Type) (U : J → CuspidalOperatorRealization L r)
    (D : ∀ j, CuspidalSpectralPresentation.{0, 0} (U j))
    (hD : ∀ j, HasIrreducibleAdmissibleComponents (D j)) (a₀ : ℂ),
    Function.Injective (fun j => (U j).isoClass) ∧
    (∀ j, SameInducedEulerPolynomials (K := K) P (D j)) ∧
    (∀ s : L ≃ₐ[K] L, ∃ j, T.isoClass.IsGaloisConjugate s (U j).isoClass) ∧ a₀ ≠ 0 ∧
    ∀ x z, HasSum (fun i => a i * trace (Q i) (hQ i) x) z →
      HasSum (fun j => a₀ * trace (D j) (hD j) x) z

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4000 in
/-- Index the full orbit by its actual conjugate classes, assign all
classes an equal share of the total mass, and use the constant trace. -/
theorem cyclicInductionFibreOrbitCoefficients :
    CyclicInductionFibreOrbitCoefficientsStatement (K := K) T P hP := by
  intro _ X trace htrace I ρ Q hQ a hInj hEuler ha
  classical
  let orbit := Set.range (fun s : L ≃ₐ[K] L => IsoClass.galoisConj s T.isoClass)
  let J := ↥orbit
  let : Finite J := Set.finite_range (fun s : L ≃ₐ[K] L => IsoClass.galoisConj s T.isoClass)
  let : Fintype J := Fintype.ofFinite J
  have hConj (i : I) := inducedEulerCuspidalFiber K L T (ρ i) P (Q i) (hEuler i)
  have hmem (i : I) : (ρ i).isoClass ∈ orbit := by
    obtain ⟨s, hs⟩ := hConj i
    exact ⟨s, ((IsoClass.isGaloisConjugate_iff s _ _).mp hs).symm⟩
  let e (i : I) : J := ⟨(ρ i).isoClass, hmem i⟩
  let : Finite I := Finite.of_injective e (fun _ _ h => hInj (congrArg Subtype.val h))
  let : Fintype I := Fintype.ofFinite I
  let U (j : J) := T.arithmeticComap j.property.choose.toRingEquiv.symm
  have hclass (j : J) : (U j).isoClass = j.val := j.property.choose_spec
  have hInjU : Function.Injective (fun j => (U j).isoClass) := by
    intro j j' h
    apply Subtype.ext
    simpa only [hclass] using h
  have hConjU (j : J) : T.isoClass.IsGaloisConjugate j.property.choose (U j).isoClass :=
    IsoClass.isGaloisConjugate_galoisConj _ _
  choose D hD using fun j => DiscreteHeckeIsolation.exists_presentation_hasIrreducibleAdmissibleComponents.{0} (U j)
  let : Nonempty J := ⟨⟨_, ⟨1, rfl⟩⟩⟩
  let N := (Fintype.card J : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let a₀ := (∑' i, a i) / N
  refine ⟨J, U, D, hD, a₀, hInjU, ?_, ?_, div_ne_zero ha hN, ?_⟩
  · intro j
    exact eventually_inducedEulerPolynomial_eq_of_isGaloisConjugate P (D j) _ (hConjU j)
  · intro s
    let j : J := ⟨IsoClass.galoisConj s T.isoClass, ⟨s, rfl⟩⟩
    exact ⟨j, (IsoClass.isGaloisConjugate_iff s _ _).mpr (hclass j)⟩
  · intro x z hz
    have horig (i : I) : trace (Q i) (hQ i) x = trace P hP x := by
      obtain ⟨s, hs⟩ := hConj i
      rw [htrace (ρ i) (Q i) (hQ i) s hs]
    have hnew (j : J) : trace (D j) (hD j) x = trace P hP x := by
      rw [htrace (U j) (D j) (hD j) _ (hConjU j)]
    simp_rw [horig] at hz
    have hsum : HasSum a (∑' i, a i) := by
      rw [tsum_fintype]
      exact hasSum_fintype a
    rw [hz.unique (hsum.mul_right (trace P hP x))]
    simp_rw [hnew]
    apply HasSum.mul_right
    have h := hasSum_fintype (fun _ : J => a₀)
    have htot : (∑ _ : J, a₀) = ∑' i, a i := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      change N * ((∑' i, a i) / N) = ∑' i, a i
      rw [mul_comm, div_mul_cancel₀ _ hN]
    exact htot ▸ h


section LocalComponents

open MeasureTheory Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped TensorProduct FiniteExtension

universe u v

variable (p : FinitePlace K) (w : FinitePlacesAbove L p)
  (hw : ∀ q : FinitePlacesAbove L p, q = w)
  {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : L ≃ₐ[K] L) (σ₀ : E ≃ₐ[F] E) (ψ : p.adicCompletion K ⊗[K] L ≃+* E)

private local instance : w.1.asIdeal.LiesOver p.asIdeal := w.2

set_option hygiene false in local notation "θ" => ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4000 in
/-- The inverse global conjugate corresponding to a power of the
generator has the component composed with that power in the local model. -/
theorem nonempty_presentationComponentVia_equiv_of_inversePower
    (hψ : ∀ y : p.adicCompletion K ⊗[K] L,
      ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[K] _) σ y) = σ₀ (ψ y))
    (k : ℕ) {R S : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{0, 0} R) (Q : CuspidalSpectralPresentation.{0, 0} S)
    (hP : (P.localComponent w.1).IsIrreducible) (hQ : (Q.localComponent w.1).IsIrreducible)
    (hConj : R.isoClass.IsGaloisConjugate ((σ ^ k)⁻¹) S.isoClass) :
    Nonempty (Representation.Equiv
      ((presentationComponentVia P w.1 θ).comp
        (Matrix.GeneralLinearGroup.map (σ₀ ^ k : E ≃ₐ[F] E).toRingHom))
      (presentationComponentVia Q w.1 θ)) := by
  let C := uniquePlaceCompletionAutEquiv w hw
  have hcomm (y : E) : θ (σ₀ y) = C σ (θ y) := by
    change tensorUniqueCompletion p w hw (ψ.symm (σ₀ y)) = C σ (tensorUniqueCompletion p w hw (ψ.symm y))
    have h := hψ (ψ.symm y)
    rw [ψ.apply_symm_apply] at h
    rw [← h, ψ.symm_apply_apply]
    exact tensorUniqueCompletion_congr p w hw σ (ψ.symm y)
  have hpow (k : ℕ) (y : E) : θ ((σ₀ ^ k) y) = C (σ ^ k) (θ y) := by
    induction k generalizing y with
    | zero => simp [C]
    | succ k ih =>
      rw [pow_succ', pow_succ', map_mul]
      change θ (σ₀ ((σ₀ ^ k) y)) = C σ (C (σ ^ k) (θ y))
      rw [hcomm, ih]
  obtain ⟨e⟩ := CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_galoisConjugate w P Q hw ((σ ^ k)⁻¹) hConj hP hQ
  have hE (g : GeneralLinear (r + 1) E) :
      entrywiseAut ((C ((σ ^ k)⁻¹))⁻¹) (r + 1) (Matrix.GeneralLinearGroup.map (θ).toRingHom g) =
      Matrix.GeneralLinearGroup.map (θ).toRingHom
        (Matrix.GeneralLinearGroup.map (σ₀ ^ k : E ≃ₐ[F] E).toRingHom g) := by
    rw [map_inv C, inv_inv]
    apply Units.ext
    apply Matrix.ext
    intro j l
    exact (hpow k _).symm
  refine ⟨{ toLinearEquiv := e.toLinearEquiv, isIntertwining' := fun g => ?_ }⟩
  have h := e.isIntertwining' (Matrix.GeneralLinearGroup.map (θ).toRingHom g)
  change e.toLinearEquiv.toLinearMap.comp
      ((P.localComponent w.1).representation
        (entrywiseAut ((C ((σ ^ k)⁻¹))⁻¹) (r + 1) (Matrix.GeneralLinearGroup.map (θ).toRingHom g))) = _ at h
  rw [hE] at h
  exact h


variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional F E] [IsModuleTopology F E]

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private local instance glMeasurable {A : Type*} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _

private local instance glBorel {A : Type*} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance {L : Type} [Field L] [NumberField L] {r : ℕ} {w : FinitePlace L}
    (Q : LocalRealization L r w) : AddCommGroup Q.Space := Submodule.addCommGroup _

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 4000 in
/-- The characters of actual conjugate cusps agree at the distinguished
place on invariant tests and on upper members of regular matching pairs. -/
theorem cyclicInductionFibreGaloisCharacter {d : ℕ} (hσ : IsCyclicAlgebra σ d)
    (hσ₀ : IsCyclicAlgebra σ₀ d)
    (hψ : ∀ y : p.adicCompletion K ⊗[K] L,
      ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[K] _) σ y) = σ₀ (ψ y))
    {R S : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{0, 0} R) (Q : CuspidalSpectralPresentation.{0, 0} S)
    (hP : (P.localComponent w.1).IsIrreducible) (hQ : (Q.localComponent w.1).IsIrreducible)
    (s : L ≃ₐ[K] L) (hs : R.isoClass.IsGaloisConjugate s S.isoClass)
    (hPir : (presentationComponentVia P w.1 θ).IsIrreducible)
    (hPad : IsAdmissible (presentationComponentVia P w.1 θ))
    (hQad : IsAdmissible (presentationComponentVia Q w.1 θ))
    (μH : Measure (GeneralLinear (r + 1) E)) [μH.IsHaarMeasure]
    (f : SchwartzBruhat (GeneralLinear (r + 1) E))
    (hf : (∀ β : E ≃ₐ[F] E, ∀ g, f (entrywiseAut β (r + 1) g) = f g) ∨
      ∃ (κ : Fˣ →* Circle) (_ : Continuous κ) (_ : κ.ker = LocalClassField.normSubgroup F E)
        (b : Module.Basis (Fin d) F E) (e₀ : E) (_ : e₀ ≠ 0)
        (_ : σ₀ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀)
        (μG : Measure (GeneralLinear ((r + 1) * d) F)) (_ : μG.IsHaarMeasure)
        (φ : GeneralLinear ((r + 1) * d) F → ℂ),
        (∀ g, f g ≠ 0 → IsRegularSemisimple (restrictionEmbedding b (r + 1) g)) ∧
          AreKappaMatching b κ σ₀ e₀ μG μH φ f) :
    Character.distribution μH (presentationComponentVia Q w.1 θ) hQad f =
      Character.distribution μH (presentationComponentVia P w.1 θ) hPad f := by
  obtain ⟨k, hk⟩ := AuxiliaryTransfer.exists_pow_eq hσ s⁻¹
  have hs' : R.isoClass.IsGaloisConjugate ((σ ^ k)⁻¹) S.isoClass := by
    rwa [← hk, inv_inv]
  obtain ⟨e⟩ := nonempty_presentationComponentVia_equiv_of_inversePower p w hw σ σ₀ ψ hψ k P Q hP hQ hs'
  have he := (isAdmissible_iff_of_equiv e).mpr hQad
  rw [← Character.distribution_eq_of_equiv μH he hQad e]
  rcases hf with hInv | ⟨κ, hκ, hker, b, e₀, he₀, heig, μG, hμG, φ, hreg, hmatch⟩
  · let β := TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ k) (r + 1)
    have hp : MeasurePreserving β μH μH :=
      ⟨β.continuous.measurable, TwistedVanDijk.map_entrywiseAut_eq _ μH⟩
    have h := Character.distribution_comp_automorphism μH (presentationComponentVia P w.1 θ)
      β hp hPad he f
    have htest : Hecke.TestFunction.pullback β.symm.toHomeomorph f = f := by
      ext g
      change f (entrywiseAut ((σ₀ ^ k : E ≃ₐ[F] E)⁻¹) (r + 1) g) = f g
      exact hInv _ g
    rwa [htest] at h
  · exact cyclicInductionGaloisTraceInvariance F E σ₀ d (r + 1) hσ₀ (Nat.succ_pos r)
      κ hκ hker b e₀ he₀ heig _ (presentationComponentVia P w.1 θ) hPir hPad μG μH φ f
      hreg hmatch k he

end LocalComponents

end Langlands.BaseChange
