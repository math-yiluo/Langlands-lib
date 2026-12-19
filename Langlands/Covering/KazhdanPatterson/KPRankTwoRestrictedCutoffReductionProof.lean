import Langlands.Covering.KazhdanPatterson.KPRankTwoRestrictedCutoffReductionStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryLabelProjectionProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryRestrictedProductProof
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace
open Langlands.Covering.CentralCover Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints Langlands.Automorphic.DiscreteHeckeIsolation
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped Manifold ContDiff Classical
open NormalizedTwoCocycle.Extension (projection inl)
open RankTwoMoments Langlands.TraceFormula.RestrictedTensor

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local irreducible] IsTraceClass leftModulus operatorTrace
  kpFinitePlaceTwistedAdelicEmbedding kpFinitePlaceCoefficientCharacter
open scoped NNReal CategoryTheory.MonObj
open Langlands.Automorphic.GeneralLinearLocalChart
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
open Filter Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology
open Langlands.TraceFormula Langlands.Global.ArchimedeanGL ArchimedeanUnitary
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


private local instance (K : Type) [Field K] [NumberField K] : MeasurableSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace K 2
private local instance (K : Type) [Field K] [NumberField K] : BorelSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K 2

/-- Fourier decay eliminates the oscillating term for each fixed word. -/
theorem KPLineExpansion.asymptotic {W : Type} {y : ℕ → ℝ} {M : ℕ → List (W × ℕ × ℤ) → ℂ}
    (h : KPLineExpansion y M) : LineAsymptotic atTop y M := by
  obtain ⟨I, J, v, u, d, e, freq, hv, hd, hs, hu, he, ht, hf, hm⟩ := h
  exact LineAsymptotic.of_fourier hv hd hs hu he ht hf hm

private theorem normalize_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℂ} (hc : c ≠ 0) (r : ℂ) (T X B M : E →L[ℂ] E) (h : T = c • (X ∘L B)) :
    (r / c) • (T ∘L M) = (r • X) ∘L (B ∘L M) := by
  rw [h, ContinuousLinearMap.smul_comp, smul_smul, div_mul_cancel₀ _ hc,
    ContinuousLinearMap.smul_comp]
  rfl

private theorem nonzero_label {b a : ℝ} {r w : ℂ}
    (h : 0 < (if b = a then r * w else (0 : ℂ)).re) : b = a ∧ w ≠ 0 := by
  split_ifs at h with he
  · refine ⟨he, fun hz => ?_⟩
    rw [hz, mul_zero, Complex.zero_re] at h
    exact (lt_irrefl _) h
  exact False.elim ((lt_irrefl _) h)

private theorem remove_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Set (Submodule ℂ E)) (d : Submodule ℂ E → ℝ) (P : Submodule ℂ E)
    (a : ℝ) (X B : E →L[ℂ] E)
    (h : kpDiscreteTraceWeight A (((1 : ℂ) • X) ∘L (B ∘L (kpOrdinaryLabelSpace A d a).starProjection)) P =
      if d P = a then (1 : ℂ) * kpDiscreteTraceWeight A (X ∘L B) P else 0) :
    kpDiscreteTraceWeight A (X ∘L (B ∘L (kpOrdinaryLabelSpace A d a).starProjection)) P =
      if d P = a then kpDiscreteTraceWeight A (X ∘L B) P else 0 := by
  simpa only [one_smul, one_mul] using h

/-- The ordinary factor at infinity accounts for the entire weight on
finite tests of character value one. -/
theorem kpRankTwoRestrictedCutoffReduction : KPRankTwoRestrictedCutoffReductionStatement := by
  intro hres hm K _ _ _ n _ hζ C Γ ν hν hfin hne Y hY Ω hΩ htr hcY E _ _ _ _ _
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  obtain ⟨c, hvol, hprod⟩ := kpOrdinaryRestrictedProduct hres K
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol.1.ne'
  refine (hm K n c hvol hζ C ν hν hne Y hY Ω hΩ htr hcY E).elim fun V₀ h => ⟨V₀, ?_⟩
  intro V hV W σ₀ hv hfix G S tg htg t₂ sc ms bs μw hμw F ϖ q j hc U hU f π Words t B hy hB ho hs
  refine (h V hV hv hfix μw B hy hB ho hs).elim fun d hd => ⟨d, hd.1, ?_⟩
  intro B' R ρ σ U₀ ιv τ G₀ D hD
  let : ∀ v, TopologicalSpace (G₀ v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G₀ v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G₀ v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G₀ v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G₀ v) := fun v => localSplit_secondCountableTopology _ (D v)
  intro μv hμ hn hc₀ hσ _ _ m _ Test Z e Tests htc H π₀ Fv G₁
  refine (hd.2 D hD μv hn hc₀ hσ m htc).elim fun i h => h.elim fun hi hmatch => ⟨i, hi, ?_⟩
  let : ∀ p, MeasurableSpace (GeneralLinear 2 (Fv p)) := fun _ => borel _
  have : ∀ p, BorelSpace (GeneralLinear 2 (Fv p)) := fun _ => ⟨rfl⟩
  let m₀ := fun v : V => kpLinearCompletionHaar i hi 1 v.val
  have : ∀ v, (m₀ v).IsHaarMeasure := fun v =>
    (kpLinearCompletionChart v.val (i v.val) (hi v.val).1 (hi v.val).2 1).isHaarMeasure_map
      (localHaar K 1 v.val)
  intro m₁ j₀ R₀ T Match r hr U₁
  obtain ⟨A, d₀, g, hiA, hoA, hsA, hcut, harch⟩ := hmatch r hr
  obtain ⟨B₀, hb, hweight⟩ := hprod V i hi
  let M := fun a => (kpOrdinaryLabelSpace A d₀ a).starProjection
  let L := fun a s => B₀ (g a s) ∘L M a
  let GLG := GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
  let hGL := isConnectedReductive_generalLinear K (Fin (1 + 1))
  have hproj := kpOrdinaryLabelProjection (E := ↥H) π₀ (norm_canonicalL2RightAction hGL)
    A hiA hoA (discreteSpectrum K GLG hGL) hsA d₀
  let b := kpOrbitalWordScale V n r 1
  let O := fun a s f₀ => (b / (c : ℂ)) •
    (kpLinearRestrictedAction V (g a s) (kpLinearCompletionTests i hi V f₀) ∘L M a)
  have he (a s f₀) : O a s f₀ = U₁ f₀ ∘L L a s :=
    normalize_test hc0 b _ (T f₀) (B₀ (g a s)) (M a) ((hb (g a s)).2.2 f₀).1
  refine ⟨A, L, hiA, hoA, hsA, ?_, ?_, ?_⟩
  · intro a s
    obtain ⟨hfix', hcomm, htc'⟩ := hb (g a s)
    refine ⟨fun p hp x y hy => hfix' p hp (M a x) y hy, ?_, ?_⟩
    · intro p x
      have hM : Commute (M a) (R₀ (j₀ p x)) := ContinuousLinearMap.ext ((hproj a).1 (j₀ p x))
      exact (hcomm p x).mul_left hM
    · intro f₀
      exact (tcDisc (K := K) _).mpr ((hproj a).2.1 (T f₀ ∘L B₀ (g a s))
        ((tcDisc (K := K) _).mp (htc' f₀).2))
  · intro a s k f₀ hmf
    obtain ⟨y,I,J,hI,hJ,M₁,N,hy,hIc,hJc,hM,hN,hw⟩ := hcut a s k f₀ hmf
    refine ⟨y,I,J,hI,hJ,M₁,N,hy,hIc,hJc,hM.asymptotic,hN.asymptotic,?_⟩
    rw [← he]
    exact hw
  intro P hP hsp hpos W₀ _ _ ξ hξ hir hocc f₀ hunit
  obtain ⟨a,s,k,f₁,hmf,hpos⟩ := hpos
  have ha := harch P hP hsp ⟨a,s,k,f₁,hmf, by rw [← he] at hpos; exact hpos⟩
  have hh : 0 < (if d₀ P = a then b * kpDiscreteTraceWeight A (T f₁ ∘L B₀ (g a s)) P else (0 : ℂ)).re := by
    rw [← (hproj a).2.2 P hP b (T f₁) (B₀ (g a s))]
    exact hpos
  obtain ⟨hda,hne'⟩ := nonzero_label hh
  obtain ⟨X,_,_,_,σ₁,hσ₁,ho₁,ht⟩ := hweight A P hP (hiA P hP) ⟨g a s, f₁, hne'⟩
  have ht' := ht W₀ ξ hξ hir hocc
  rw [ht'] at hne'
  obtain ⟨u,Q,hu,hQ,htr⟩ := ha X σ₁ hσ₁ ho₁ ⟨s, by
    rw [hda]
    exact left_ne_zero_of_mul hne'⟩
  refine ⟨d₀ P, u, Q, hu, hQ, ?_⟩
  intro a' s'
  have hw := remove_scale A d₀ P a' (T f₀) (B₀ (g a' s'))
    ((hproj a').2.2 P hP 1 (T f₀) (B₀ (g a' s')))
  refine hw.trans ?_
  split_ifs with h
  · subst a'
    rw [ht', Finset.prod_eq_one (fun p _ => hunit p), mul_one]
    exact htr s'
  rfl

end Langlands.KazhdanPatterson
