import Langlands.BaseChange.CyclicInductionFibreFromFactoredTraces
import Langlands.BaseChange.CyclicInductionFibreTraceSumsTransport

/-! # The trace fibre from comparisons on the two actual completions -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Unramified Langlands.Correspondence
open Langlands.TraceFormula
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField TensorProduct FiniteExtension

universe u v uW

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {r n d : ℕ} (p : FinitePlace K) (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
  (φ : p.adicCompletion K ≃+* F) (ψ : p.adicCompletion K ⊗[K] L ≃+* E)
  (hn : n + 1 = (r + 1) * d) (σ : L ≃ₐ[K] L) (σ₀ : E ≃ₐ[F] E)
  (κ : Fˣ →* Circle) (b : Module.Basis (Fin d) F E) (e₀ : E)

set_option hygiene false in local notation "θ" => ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv
set_option hygiene false in local notation "G" => GeneralLinear ((r + 1) * d) F
set_option hygiene false in local notation "H" => GeneralLinear (r + 1) E

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

set_option hygiene false in local notation "GLK" => GeneralLinear (n + 1) (p.adicCompletion K)
set_option hygiene false in local notation "GLL" => GeneralLinear (r + 1) (w.1.adicCompletion L)

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4400 in
/-- The arithmetic trace comparison may be supplied on the actual completions.
Use the same lower conjugation in the pulled-back tests and in the measure on
the prescribed group. The trace sums and selection then give the prescribed fibre. -/
def CyclicInductionFibreOfCompletionTracesStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] {r n d : ℕ}
    (p : FinitePlace K) (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (φ : p.adicCompletion K ≃+* F) (ψ : p.adicCompletion K ⊗[K] L ≃+* E) (hn : n + 1 = (r + 1) * d)
    (σ : L ≃ₐ[K] L) (σ₀ : E ≃ₐ[F] E) (κ : Fˣ →* Circle) (b : Module.Basis (Fin d) F E) (e₀ : E)
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) : Prop :=
  IsCyclicAlgebra σ d → IsCyclicAlgebra σ₀ d →
  ∀ (hφ : Continuous φ) (hφ' : Continuous φ.symm),
  (∀ a : p.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
  (∀ y : p.adicCompletion K ⊗[K] L,
    ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[K] _) σ y) = σ₀ (ψ y)) →
  ∀ (hθ : Continuous θ) (hθ' : Continuous (θ).symm),
  Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
  e₀ ≠ 0 → σ₀ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
  ∀ (g₀ : G) (μK : Measure GLK) [μK.IsHaarMeasure] (μL : Measure GLL) [μL.IsHaarMeasure],
    let eG := (fibreReindexedGroupEquiv p φ hφ hφ' hn).symm.trans (continuousInnerEquiv g₀)
    let eH := (generalLinearRingEquiv (n := r + 1) θ hθ hθ').symm
    let X := CyclicInductionModelMatchingPair σ₀ κ b e₀ (μK.map eG) (μL.map eH)
  ∀ (fSel : SchwartzBruhat H) (S : Finset (FinitePlace K)) (I J : Type)
    (R : I → CuspidalOperatorRealization L r) (P : ∀ i, CuspidalSpectralPresentation.{0, 0} (R i))
    (T : J → CuspidalOperatorRealization K n) (Q : ∀ j, CuspidalSpectralPresentation.{0, 0} (T j)),
    (∀ i, HasUnitaryCentralCharacter (R i)) →
    (∀ j, HasUnitaryCentralCharacter (T j)) →
  ∀ (hP : ∀ i, HasIrreducibleAdmissibleComponents (P i))
    (hQ : ∀ j, HasIrreducibleAdmissibleComponents (Q j)),
    Function.Injective (fun i => (R i).isoClass) → Function.Injective (fun j => (T j).isoClass) →
  ∀ (A : ∀ j, Module.End ℂ ((Q j).localComponent p).Space),
    (∀ j, IsKappaIntertwiner (κ.comp (Units.map φ.toMonoidHom)) ((Q j).localComponent p).representation (A j)) →
    let V := {q : FinitePlace K // q ∉ S}
    let Hq := fun q : V => SphericalHeckeAlgebra (CompletionPadic.padicField q.1) n
    let ord (i : I) := Character.distribution μL ((P i).localComponent w.1).representation (hP i w.1).2
    let wt (j : J) := twistedDistribution μK ((Q j).localComponent p).representation (hQ j p).2 (A j)
  ∀ (χ : I ⊕ J → (q : V) → Hq q →ₐ[ℂ] ℂ)
    (s : I ⊕ J → V → Eigenvalues (n + 1)) (a : I → ℂ) (c : J → ℂ) (C : ℂ),
    (∀ z (q : V), IsSatakeCharacter (CompletionPadic.padicField q.1) n (s z q) (χ z q)) →
    (∀ i (q : V), ∃ h : ∀ w' : FinitePlacesAbove L q.1, w'.1 ∉ (P i).spectralSystem.exceptional,
      (s (.inl i) q).eulerPolynomial = (P i).spectralSystem.inducedEulerPolynomial q.1 h) →
    (∀ j (q : V), ∃ h : q.1 ∉ (Q j).spectralSystem.exceptional,
      (s (.inr j) q).eulerPolynomial = (Q j).spectralSystem.eulerPolynomial q.1 h) →
    (∀ (q : V) (h : Hq q), ∃ B : ℝ, ∀ z, ‖χ z q h‖ ≤ B) →
    (∀ (q : V) (h : Hq q), ∃ h' : Hq q, ∀ z, χ z q h' = starRingEnd ℂ (χ z q h)) →
    (∀ (x : X) (U : Finset V) (h : (q : V) → Hq q), ∃ α β : ℂ,
      HasSum (fun i => (a i * ord i (Hecke.TestFunction.pullback eH.toHomeomorph x.val.2)) *
        ∏ q ∈ U, χ (.inl i) q (h q)) α ∧
      HasSum (fun j => (c j * wt j (Hecke.TestFunction.pullback eG.toHomeomorph x.val.1)) *
        ∏ q ∈ U, χ (.inr j) q (h q)) β ∧ α = C * β) →
    (∀ (g : E ≃ₐ[F] E) x, fSel (entrywiseAut g (r + 1) x) = fSel x) →
    (∀ i, ord i (Hecke.TestFunction.pullback eH.toHomeomorph fSel) ≠ 0 → ∃ s₀ : E ≃ₐ[F] E,
      IsUnitaryUnramifiedDeterminantTwist ((presentationComponentVia (P i) w.1 θ).comp
        (TwistedVanDijk.entrywiseContinuousAut s₀ (r + 1)).symm.toMonoidHom) τ) →
    (∃ z, HasSum (fun i => a i * ord i (Hecke.TestFunction.pullback eH.toHomeomorph fSel)) z ∧ z ≠ 0) →
    CyclicInductionFibreTraceData hn p w.1 φ θ b κ σ₀ e₀ (fun _ Q =>
      Nonempty ((presentationComponentVia Q w.1 θ).Equiv τ))

private theorem hasSum_swap_factors {J : Type} (a b c : J → ℂ) (z : ℂ) :
    HasSum (fun j => (a j * b j) * c j) z ↔ HasSum (fun j => (a j * c j) * b j) z := by
  have h : (fun j => (a j * b j) * c j) = fun j => (a j * c j) * b j :=
    funext fun j => mul_right_comm (a j) (b j) (c j)
  rw [h]

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 4400 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicInductionFibreOfCompletionTraces
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) :
    CyclicInductionFibreOfCompletionTracesStatement p w hw φ ψ hn σ σ₀ κ b e₀ τ := by
  intro hσ hσ₀ hφ hφ' hψbase hψ hθ hθ' hκ hker he₀ heig g₀ μK _ μL _
    eG eH X fSel S I J R P T Q hRU hTU hRP hTQ hInjR hInjT A hA V Hq ord wt
    χ s a c C hSat hLabelR hLabelT hBound hStar hCompare hInv hSel hNonzero
  let μG := μK.map eG
  let μH := μL.map eH
  let : μG.IsHaarMeasure := eG.isHaarMeasure_map μK
  let : μH.IsHaarMeasure := eH.isHaarMeasure_map μL
  obtain ⟨hP, hQ, B, hB, hTrans⟩ := cyclicInductionFibreTraceSumsTransport.{u, v} K L p w.1 n r
    ((r + 1) * d) hn F E φ hφ hφ' θ hθ hθ' κ g₀ μK μL I J R T P Q
    (fun i => (hRP i w.1).2) (fun j => (hTQ j p).2) A hA
  have hOrd (i : I) : Character.distribution μH (presentationComponentVia (P i) w.1 θ) (hP i) fSel =
      ord i (Hecke.TestFunction.pullback eH.toHomeomorph fSel) := by
    let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
    let : (μH.map e).IsHaarMeasure := e.isHaarMeasure_map μH
    have hμ : μH.map e = μL := MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv
    obtain ⟨hP', hEq⟩ := fibreOrdinaryDistributionTransport L r (R i) (P i) w.1 E θ hθ hθ' (hRP i w.1).2
    refine (hEq μH fSel).trans ?_
    simp only [← twistedDistribution_one]
    exact congrArg (fun D : Distribution _ => D (Hecke.TestFunction.pullback eH.toHomeomorph fSel))
      (TwistedLeviPaleyWiener.twistedDistribution_congr_measure hμ
        ((P i).localComponent w.1).representation (hRP i w.1).2 1)
  refine cyclicInductionFibreFromFactoredTraces p w hw φ ψ hn σ σ₀ κ b e₀ τ hσ hσ₀ hφ' hψbase hψ
    hθ hθ' hκ hker he₀ heig μG μH fSel S I J R P T Q hRU hTU hRP hTQ hInjR hInjT hP hQ B hB
    χ s a c C hSat hLabelR hLabelT hBound hStar ?_ hInv (fun i hi => hSel i (by rwa [← hOrd i])) ?_
  · intro x U h
    obtain ⟨α, β, hα, hβ, hEq⟩ := hCompare x U h
    let bL i := ∏ q ∈ U, χ (.inl i) q (h q)
    let bK j := ∏ q ∈ U, χ (.inr j) q (h q)
    let a' i := a i * bL i
    let c' j := c j * bK j
    have hα' := (hTrans a' c' x.val.1 x.val.2 α).1.mpr
      ((hasSum_swap_factors a (fun i => ord i _) bL α).mp hα)
    have hβ' := (hTrans a' c' x.val.1 x.val.2 β).2.mpr
      ((hasSum_swap_factors c (fun j => wt j _) bK β).mp hβ)
    exact ⟨α, β, (hasSum_swap_factors a _ bL α).mpr hα', (hasSum_swap_factors c _ bK β).mpr hβ', hEq⟩
  · obtain ⟨z, hz, hne⟩ := hNonzero
    exact ⟨z, (hTrans a c 0 fSel z).1.mpr hz, hne⟩

end Langlands.BaseChange
