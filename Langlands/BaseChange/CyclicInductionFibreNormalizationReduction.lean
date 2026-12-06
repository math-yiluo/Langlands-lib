import Langlands.BaseChange.CyclicInductionFibrePresentationTwist
import Langlands.BaseChange.CyclicInductionFibreReferenceNormalization
import Langlands.BaseChange.CyclicInductionFibreSpectralNormTwist

/-! # Exact component normalization of a cyclic induction fibre trace comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Automorphic Global Global.AdelicFunctoriality JacquetLanglands Langlands.Unramified
open MeasureTheory HarmonicAnalysis
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open scoped NumberField FiniteExtension TensorProduct

universe u v uW

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1500000 in
/-- The fibre trace data with a supplied condition on the reference presentation. -/
def CyclicInductionFibreTraceData
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E]
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    {n r d : ℕ} (hn : n + 1 = (r + 1) * d)
    (p : FinitePlace K) (w : FinitePlace L)
    (φ : p.adicCompletion K ≃+* F) (θ : E ≃+* w.adicCompletion L)
    (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (e₀ : E)
    (Reference : ∀ T : CuspidalOperatorRealization L r, CuspidalSpectralPresentation.{0, 0} T →
      Prop) : Prop :=
  haveI := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
  haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  letI : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  haveI : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  ∃ (μG : Measure (GeneralLinear ((r + 1) * d) F)) (_ : μG.IsHaarMeasure)
    (μH : Measure (GeneralLinear (r + 1) E)) (_ : μH.IsHaarMeasure)
    (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{0, 0} T),
    HasIrreducibleAdmissibleComponents P ∧ Reference T P ∧
    ∃ (I : Type) (ρ : I → CuspidalOperatorRealization L r)
      (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (ρ i))
      (hQ : ∀ i, IsAdmissible (presentationComponentVia (Q i) w θ))
      (a : I → ℂ) (a₀ : ℂ),
      Function.Injective (fun i => (ρ i).isoClass) ∧
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧
      (∀ i, ∀ᶠ p' : FinitePlace K in Filter.cofinite,
        ∃ (h : ∀ w' : FinitePlacesAbove L p', w'.1 ∉ P.spectralSystem.exceptional)
          (h' : ∀ w' : FinitePlacesAbove L p', w'.1 ∉ (Q i).spectralSystem.exceptional),
          SpectralSystem.inducedEulerPolynomial P.spectralSystem p' h =
            SpectralSystem.inducedEulerPolynomial (Q i).spectralSystem p' h') ∧
      (∀ g : L ≃ₐ[K] L, ∃ i, T.isoClass.IsGaloisConjugate g (ρ i).isoClass) ∧
      (∀ i (g : L ≃ₐ[K] L), T.isoClass.IsGaloisConjugate g (ρ i).isoClass → a i = a₀) ∧
      a₀ ≠ 0 ∧
      ∃ (J : Type) (Ξ : J → CuspidalOperatorRealization K n)
        (D : ∀ j, CuspidalSpectralPresentation.{0, 0} (Ξ j))
        (hD : ∀ j, IsAdmissible (presentationComponentReindexed (D j) p φ hn))
        (A : ∀ j, Module.End ℂ ((D j).localComponent p).Space) (c : J → ℂ),
        Function.Injective (fun j => (Ξ j).isoClass) ∧
        (∀ j, HasUnitaryCentralCharacter (Ξ j) ∧
          HasIrreducibleAdmissibleComponents (D j) ∧
          (D j).spectralSystem.IsArithmeticWeakInductionOf P.spectralSystem ∧
          IsKappaIntertwiner κ (presentationComponentReindexed (D j) p φ hn) (A j)) ∧
        ∀ (Φ : SchwartzBruhat (GeneralLinear ((r + 1) * d) F))
          (f : SchwartzBruhat (GeneralLinear (r + 1) E)),
          IsRegularSupported Φ →
          (∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b (r + 1) h)) →
          AreKappaMatching b κ σ₀ e₀ μG μH Φ f →
          ∃ s : ℂ,
            HasSum (fun i => a i * Character.distribution μH
              (presentationComponentVia (Q i) w θ) (hQ i) f) s ∧
            HasSum (fun j => c j * twistedDistribution μG
              (presentationComponentReindexed (D j) p φ hn) (hD j) (A j) Φ) s

set_option maxHeartbeats 1500000 in
/-- An exact distinguished component can be recovered from a fibre trace
comparison for a unitary reference cusp with that component up to unramified twist. -/
def CyclicInductionFibreNormalizationReductionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (p : FinitePlace K) (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (φ : p.adicCompletion K ≃+* F) (ψ : p.adicCompletion K ⊗[K] L ≃+* E),
    Continuous φ.symm →
    (∀ x : p.adicCompletion K, ψ (x ⊗ₜ[K] (1 : L)) = algebraMap F E (φ x)) →
    ∀ (n r d : ℕ) (hn : n + 1 = (r + 1) * d)
      (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (e₀ : E)
      (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W),
    let θ := ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv
    CyclicInductionFibreTraceData hn p w.1 φ θ b κ σ₀ e₀ (fun T P =>
      HasUnitaryCentralCharacter T ∧ ∃ η : (w.1.adicCompletion L)ˣ →* ℂˣ,
        (∀ z : (w.1.adicCompletion L)ˣ, Valued.v (z : w.1.adicCompletion L) = 1 → η z = 1) ∧
        (∀ z, ‖(η z : ℂ)‖ = 1) ∧
        Nonempty ((twist (η.comp GeneralLinear.determinant)
          (τ.comp (Matrix.GeneralLinearGroup.map θ.symm.toRingHom))).Equiv
          (P.localComponent w.1).representation)) →
    CyclicInductionFibreTraceData hn p w.1 φ θ b κ σ₀ e₀ (fun _ P =>
      Nonempty ((presentationComponentVia P w.1 θ).Equiv τ))

set_option maxHeartbeats 7500000 in
theorem cyclicInductionFibreNormalizationReduction :
    CyclicInductionFibreNormalizationReductionStatement.{u, v, uW} := by
  intro F _ _ _ _ E _ _ _ _ _ _ _ K L _ _ _ _ _ _ _ p w hw φ ψ hφ hψ n r d hn b κ σ₀ e₀ W _ _
    τ θ h
  obtain ⟨μG, hμG, μH, hμH, T, P, hP, ⟨hT, η, hη, hnormη, hlocal⟩,
    I, ρ, Q, hQ, a, a₀, hρ, hQadm, heuler, hconj, ha, ha₀,
    J, Ξ, D, hD, A, c, hΞ, hside, hsum⟩ := h
  obtain ⟨t, _, _, hP', hτ⟩ :=
    cyclicInductionFibreReferenceNormalization L r T P hT hP w.1 E θ W τ η hη hnormη hlocal
  let s := (t : ℂ) * Complex.I
  let χ := HeckeCharacter.normPower K s
  let ξ := HeckeCharacter.normPower L s
  have htrace := cyclicInductionFibrePresentationTwist K L p w hw F E φ ψ hφ hψ n r d hn
    b κ σ₀ e₀ χ μG μH I J ρ Ξ Q D hQ hD A a c (fun j => (hside j).2.2.2) hsum
  have hξ : χ.normComp (L := L) = ξ := LocalFactor.NonabelianBrauer.normComp_normPower s
  dsimp only at htrace
  rw [hξ] at htrace
  obtain ⟨hQ', hD', B, hB, hsum'⟩ := htrace
  obtain ⟨heuler', hind'⟩ := cyclicInductionFibreSpectralNormTwist.{0, 0, 0}.2 K L r T P s
  unfold CyclicInductionFibreTraceData
  refine ⟨μG, hμG, μH, hμH, T.heckeDeterminantTwist ξ, P.heckeDeterminantTwist ξ,
    ?_, ?_, ?_⟩
  · exact hP'
  · change Nonempty ((presentationComponentVia (P.heckeDeterminantTwist ξ) w.1 θ).Equiv τ)
    dsimp only [ξ, s]
    exact hτ
  let ρ' := fun i => (ρ i).heckeDeterminantTwist ξ
  let Q' : ∀ i, CuspidalSpectralPresentation.{0, 0} (ρ' i) := fun i =>
    (Q i).heckeDeterminantTwist ξ
  refine ⟨I, ρ', Q', ?_, a, a₀, ?_, ?_, ?_, ?_, ?_, ha₀, ?_⟩
  · intro i
    dsimp only [Q', ρ', θ]
    exact hQ' i
  · intro i i' hi
    dsimp only [ρ'] at hi
    exact hρ ((isoClass_normPower_eq_iff (ρ i) (ρ i') s).mp hi)
  · intro i
    dsimp only [Q', ρ']
    exact (Q i).heckeDeterminantTwist_hasIrreducibleAdmissibleComponents ξ (hQadm i)
  · intro i
    dsimp only [Q', ρ', ξ]
    exact heuler' (ρ i) (Q i) (heuler i)
  · intro g
    obtain ⟨i, hi⟩ := hconj g
    exact ⟨i, (isArithmeticTransport_normPower_iff g.toRingEquiv T (ρ i) s).mpr hi⟩
  · intro i g hi
    exact ha i g ((isArithmeticTransport_normPower_iff g.toRingEquiv T (ρ i) s).mp hi)
  · let Ξ' := fun j => (Ξ j).heckeDeterminantTwist χ
    let D' : ∀ j, CuspidalSpectralPresentation.{0, 0} (Ξ' j) := fun j =>
      (D j).heckeDeterminantTwist χ
    have hD₁ : ∀ j, IsAdmissible (presentationComponentReindexed (D' j) p φ hn) := by
      dsimp only [D', Ξ']
      exact hD'
    let B' : ∀ j, Module.End ℂ ((D' j).localComponent p).Space := by
      dsimp only [D', Ξ']
      exact B
    refine ⟨J, Ξ', D', hD₁, B', c, ?_, ?_, ?_⟩
    · intro j j' hj
      dsimp only [Ξ'] at hj
      exact hΞ ((isoClass_normPower_eq_iff (Ξ j) (Ξ j') s).mp hj)
    · intro j
      dsimp only [D', Ξ', B']
      exact ⟨TraceFormula.hasUnitaryCentralCharacter_heckeDeterminantTwist (r := n) (hside j).1 χ
        (NormPowerTwist.norm_normPower_ofReal_mul_I t),
        (D j).heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ (hside j).2.1,
        hind' n (Ξ j) (D j) (hside j).2.2.1, hB j⟩
    · dsimp only [Q', ρ', θ, D', Ξ', B']
      exact hsum'

end Langlands.BaseChange
