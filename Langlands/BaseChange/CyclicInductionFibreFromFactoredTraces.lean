import Langlands.BaseChange.CyclicInductionSelectedFibre
import Langlands.BaseChange.CyclicInductionFibreNormalizationReduction
import Langlands.TraceFormula.CyclicInductionHeckeFibreExtraction

/-! # The trace identity from factored Hecke trace expansions -/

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

/-- The domain of the localized comparison, with the original local
measure normalization and restriction-regular support on both sides. -/
abbrev CyclicInductionModelMatchingPair (μG : Measure G) (μH : Measure H) :=
  {x : SchwartzBruhat G × SchwartzBruhat H //
    IsRegularSupported ⇑x.1 ∧
    (∀ g, x.2 g ≠ 0 → IsRegularSemisimple (restrictionEmbedding b (r + 1) g)) ∧
    AreKappaMatching b κ σ₀ e₀ μG μH x.1 x.2}

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
/-- Factored Hecke trace comparisons for all regular local matching pairs
and a nonzero trace with the same outside factors at an invariant selecting
test give the fibre identity with the prescribed inducing component. -/
def CyclicInductionFibreFromFactoredTracesStatement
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
  Continuous φ.symm →
  (∀ a : p.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
  (∀ y : p.adicCompletion K ⊗[K] L,
    ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[K] _) σ y) = σ₀ (ψ y)) →
  Continuous θ → Continuous (θ).symm →
  Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
  e₀ ≠ 0 → σ₀ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
  ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
  ∀ (fSel : SchwartzBruhat H) (S : Finset (FinitePlace K)) (I J : Type)
    (R : I → CuspidalOperatorRealization L r) (P : ∀ i, CuspidalSpectralPresentation.{0, 0} (R i))
    (T : J → CuspidalOperatorRealization K n) (Q : ∀ j, CuspidalSpectralPresentation.{0, 0} (T j)),
    (∀ i, HasUnitaryCentralCharacter (R i)) →
    (∀ j, HasUnitaryCentralCharacter (T j)) →
    (∀ i, HasIrreducibleAdmissibleComponents (P i)) →
    (∀ j, HasIrreducibleAdmissibleComponents (Q j)) →
    Function.Injective (fun i => (R i).isoClass) → Function.Injective (fun j => (T j).isoClass) →
  ∀ (hP : ∀ i, IsAdmissible (presentationComponentVia (P i) w.1 θ))
    (hQ : ∀ j, IsAdmissible (presentationComponentReindexed (Q j) p φ hn))
    (A : ∀ j, Module.End ℂ ((Q j).localComponent p).Space),
    (∀ j, IsKappaIntertwiner κ (presentationComponentReindexed (Q j) p φ hn) (A j)) →
    let V := {q : FinitePlace K // q ∉ S}
    let Hq := fun q : V => SphericalHeckeAlgebra (CompletionPadic.padicField q.1) n
    letI : ∀ q : V, Semiring (Hq q) := fun _ => inferInstance
    letI : ∀ q : V, Algebra ℂ (Hq q) := fun _ => inferInstance
    let X := CyclicInductionModelMatchingPair σ₀ κ b e₀ μG μH
    let ord (i : I) := Character.distribution μH (presentationComponentVia (P i) w.1 θ) (hP i)
    let wt (j : J) := twistedDistribution μG (presentationComponentReindexed (Q j) p φ hn) (hQ j) (A j)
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
      HasSum (fun i => (a i * ord i x.val.2) * ∏ q ∈ U, χ (.inl i) q (h q)) α ∧
      HasSum (fun j => (c j * wt j x.val.1) * ∏ q ∈ U, χ (.inr j) q (h q)) β ∧ α = C * β) →
    (∀ (g : E ≃ₐ[F] E) x, fSel (entrywiseAut g (r + 1) x) = fSel x) →
    (∀ i, ord i fSel ≠ 0 → ∃ s₀ : E ≃ₐ[F] E,
      IsUnitaryUnramifiedDeterminantTwist ((presentationComponentVia (P i) w.1 θ).comp
        (TwistedVanDijk.entrywiseContinuousAut s₀ (r + 1)).symm.toMonoidHom) τ) →
    (∃ z, HasSum (fun i => a i * ord i fSel) z ∧ z ≠ 0) →
    CyclicInductionFibreTraceData hn p w.1 φ θ b κ σ₀ e₀ (fun _ Q =>
      Nonempty ((presentationComponentVia Q w.1 θ).Equiv τ))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Isolate a nonzero label fibre, choose the reference conjugate,
equalize its orbit coefficients and remove the unramified twist. -/
theorem cyclicInductionFibreFromFactoredTraces
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) :
    CyclicInductionFibreFromFactoredTracesStatement p w hw φ ψ hn σ σ₀ κ b e₀ τ := by
  intro hσ hσ₀ hφ' hψbase hψ hθ hθ' hκ hker he₀ heig μG _ μH _ fSel S I J R P T Q
    hRU hTU hRP hTQ hInjR hInjT hP hQ A hA V Hq X ord wt χ s a c C hSat hLabelR hLabelT
    hB hStar hCompare hInv hSel hNonzero
  classical
  let : Module.Finite K L := hσ.1
  let : Finite (L ≃ₐ[K] L) := inferInstance
  have hn' : n + 1 = (r + 1) * Module.finrank K L := hσ.2.1.symm ▸ hn
  have hExtract (i : I) := cyclicInductionHeckeFibreExtraction K L n r hn' S I J X
    (fun i => (P i).spectralSystem) (fun j => (Q j).spectralSystem) χ s a c (fun i x => ord i x.val.2)
    (fun j x => wt j x.val.1) C hSat hLabelR hLabelT hB hStar hCompare i
  let eH := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
  have locIr {U : CuspidalOperatorRealization L r} (D : CuspidalSpectralPresentation.{0, 0} U)
      (h : HasIrreducibleAdmissibleComponents D) : (presentationComponentVia D w.1 θ).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff (D.localComponent w.1).representation eH).mpr (h w.1).1
  have locAd {U : CuspidalOperatorRealization L r} (D : CuspidalSpectralPresentation.{0, 0} U)
      (h : HasIrreducibleAdmissibleComponents D) : IsAdmissible (presentationComponentVia D w.1 θ) :=
    isAdmissible_comp_continuousMulEquiv (D.localComponent w.1).representation eH (h w.1).2
  obtain ⟨z, hz, hz0⟩ := hNonzero
  obtain ⟨i₀, hi₀, ha⟩ := cyclicInductionSelectedFibre I _ (fun i => χ (.inl i)) R P a
    (fun i => ord i fSel) z
    (fun i j h => (hExtract i).2.1 ⟨j, fun q => (congrFun h q).symm⟩)
    (fun i j g hg => (cyclicInductionFibreGaloisCharacter p w hw σ σ₀ ψ hσ hσ₀ hψ (P i) (P j)
      (hRP i w.1).1 (hRP j w.1).1 g hg (locIr (P i) (hRP i)) (hP i) (hP j) μH fSel (Or.inl hInv)).symm)
    hz hz0
  let : ∀ q : V, Semiring (Hq q) := fun _ => inferInstance
  let : ∀ q : V, Algebra ℂ (Hq q) := fun _ => inferInstance
  let I₀ := HeckeCharacterFiber (fun i => χ (.inl i)) (χ (.inl i₀))
  let J₀ := HeckeCharacterFiber (fun j => χ (.inr j)) (χ (.inl i₀))
  have hMass : (∑' i : I₀, a i.val) ≠ 0 := by
    let e : I₀ ≃ {i : I // χ (.inl i) = χ (.inl i₀)} :=
      Equiv.subtypeEquivRight fun _ => funext_iff.symm
    rwa [← e.tsum_eq (fun i => a i.val)] at ha
  obtain ⟨s₀, hs₀⟩ := hSel i₀ hi₀
  obtain ⟨R₀, P₀, g, hg, hR₀, hP₀, hRef⟩ := cyclicInductionFibreReferenceOfConjugateTwist p w hw ψ
    σ σ₀ hσ₀ hψ hθ hθ' (R i₀) (P i₀) (hRU i₀) (hRP i₀ w.1).1 τ s₀ hs₀
  have hE₀ := eventually_inducedEulerPolynomial_eq_of_isGaloisConjugate (P i₀) P₀ g hg
  have hLeft (i : I₀) : SameInducedEulerPolynomials (K := K) P₀ (P i.val) := by
    filter_upwards [hE₀, (hExtract i₀).2.1 i] with q h₁ h₂
    obtain ⟨_, hP₀q, hEq₀⟩ := h₁
    obtain ⟨_, hPiq, hEqi⟩ := h₂
    exact ⟨hP₀q, hPiq, hEq₀.symm.trans hEqi⟩
  have hRight (j : J₀) : (Q j.val).spectralSystem.IsArithmeticWeakInductionOf P₀.spectralSystem := by
    have hj := (hExtract i₀).2.2.1 j
    refine ⟨hj.1, ?_⟩
    filter_upwards [hE₀, hj.2] with q h₁ h₂
    obtain ⟨_, hP₀q, hEq₀⟩ := h₁
    obtain ⟨hQjq, _, hram, hEqj⟩ := h₂
    exact ⟨hQjq, hP₀q, hram, hEqj.trans hEq₀⟩
  let tr {U : CuspidalOperatorRealization L r} (D : CuspidalSpectralPresentation.{0, 0} U)
      (h : HasIrreducibleAdmissibleComponents D) (x : X) :=
    Character.distribution μH (presentationComponentVia D w.1 θ) (locAd D h) x.val.2
  have hTr (U : CuspidalOperatorRealization L r) (D : CuspidalSpectralPresentation.{0, 0} U)
      (h : HasIrreducibleAdmissibleComponents D) (g' : L ≃ₐ[K] L)
      (hg' : R₀.isoClass.IsGaloisConjugate g' U.isoClass) : tr D h = tr P₀ hP₀ := by
    funext x
    exact cyclicInductionFibreGaloisCharacter p w hw σ σ₀ ψ hσ hσ₀ hψ P₀ D (hP₀ w.1).1 (h w.1).1
      g' hg' (locIr P₀ hP₀) (locAd P₀ hP₀) (locAd D h) μH x.val.2
      (Or.inr ⟨κ, hκ, hker, b, e₀, he₀, heig, μG, inferInstance, x.val.1, x.property.2⟩)
  obtain ⟨O, U, D, hD, a₀, hInjU, hEuler, hOrbit, ha₀, hSum⟩ :=
    cyclicInductionFibreOrbitCoefficients (K := K) R₀ P₀ hP₀ X (fun {U} => @tr U) hTr
      I₀ (fun i => R i.val) (fun i => P i.val) (fun i => hRP i.val) (fun i => a i.val)
      (fun _ _ h => Subtype.ext (hInjR h)) hLeft hMass
  refine cyclicInductionFibreNormalizationReduction F E K L p w hw φ ψ hφ' hψbase n r d hn b κ σ₀ e₀
    W τ ⟨μG, inferInstance, μH, inferInstance, R₀, P₀, hP₀, ⟨hR₀, hRef⟩, O, U, D,
      fun j => locAd (D j) (hD j), fun _ => a₀, a₀, hInjU, hD, hEuler, hOrbit, fun _ _ _ => rfl, ha₀,
      J₀, fun j => T j.val, fun j => Q j.val, fun j => hQ j.val, fun j => A j.val,
      fun j => C * c j.val, (fun _ _ h => Subtype.ext (hInjT h)),
      fun j => ⟨hTU j.val, hTQ j.val, hRight j, hA j.val⟩, ?_⟩
  intro φ' f hRegular hUpper hMatching
  let x : X := ⟨(φ', f), ⟨hRegular, hUpper, hMatching⟩⟩
  obtain ⟨z, hL, hR⟩ := (hExtract i₀).2.2.2 x
  exact ⟨z, hSum x z hL, hR⟩

end Langlands.BaseChange
