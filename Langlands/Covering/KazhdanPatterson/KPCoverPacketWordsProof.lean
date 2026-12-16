import Langlands.Covering.KazhdanPatterson.KPCoverPacketWordsStatement
import Langlands.Covering.KazhdanPatterson.KPPacketLabelWeightProof
import Langlands.Covering.KazhdanPatterson.KPCentralLabelTraceProof
import Langlands.Covering.KazhdanPatterson.KPTamePacketExpansionProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open scoped Manifold ContDiff
open NormalizedTwoCocycle.Extension (projection)
set_option backward.isDefEq.respectTransparency false

open RankTwoMoments Langlands.TraceFormula.RestrictedTensor
open scoped Classical
open Filter
attribute [local irreducible] IsTraceClass leftModulus operatorTrace
set_option synthInstance.maxHeartbeats 360000

private theorem finite_exceptions {I : Type} {p : I → Prop} (hp : ∀ᶠ i in cofinite, p i) :
    ∃ S : Finset I, ∀ i ∉ S, p i := by
  have h : {i | ¬ p i}.Finite := hp
  exact ⟨h.toFinset, fun i hi => not_not.mp fun hn => hi (h.mem_toFinset.mpr hn)⟩

open scoped _root_.InnerProductSpace

private theorem joint_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [ChartedSpace E Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] (m : Measure Γ) [m.IsHaarMeasure] {F : Type}
    (d : ℝ) (c : F → ℂ) (w u : ℝ → ManifoldTestFunction 𝓘(ℝ, E) Γ → F → ℂ)
    (he : ∀ a s k, w a s k = u a s k)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Γ →* (H →L[ℂ] H)} (hc : IsContinuousRepresentation σ)
    (hu : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) (hir : IsTopologicallyIrreducible σ)
    (ht : ∀ s, let T := integratedManifoldTestAction 𝓘(ℝ, E) σ hc m s
               let Q := T.adjoint ∘L T
               IsTraceClass Q ∧ ∀ a k, u a s k = if d = a then c k * operatorTrace Q else 0) :
    ∃ p, KPManifoldTraceFactor 𝓘(ℝ, E) m p ∧
      ∀ a s k, w a s k = if d = a then c k * p s else 0 := by
  let p := fun s =>
    let T := integratedManifoldTestAction 𝓘(ℝ, E) σ hc m s
    operatorTrace (T.adjoint ∘L T)
  exact ⟨p, ⟨H, inferInstance, inferInstance, inferInstance, σ, hc, hu, hir,
    fun s => ⟨(ht s).1, rfl⟩⟩, fun a s k => (he a s k).trans ((ht s).2 a k)⟩

/-- Express the weight formula in terms of the adelic data of a positive rank cover. -/
private theorem weight_pos {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} (C₀ : KPTraceCoverData hζ r 0)
    (hr : ∃ u : ℕ, r = u + 1) :
  letI := C₀.topology
  letI := C₀.group
  let A := C₀.datum
  let ε := C₀.ε.val
  ∀ (ν : Measure (KPAutomorphicQuotient A C₀.rationalLift))
    (hν : IsKPQuotientRightInvariant A C₀.rationalLift ν) [IsFiniteMeasure ν],
  ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V →
  let τ := fun v => (kpFinitePlaceTwistedCocycle hζ v 0 C₀.hc C₀.ρ).Extension
  ∀ (j : ∀ v, τ v →* A.cocycle.Extension) (b : A.RestrictedLocalCovers →* A.cocycle.Extension)
    (ι₀ : ∀ v, τ v →* A.RestrictedLocalCovers),
  j = (fun v => (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v 0 C₀.hc C₀.ρ C₀.hJ
    C₀.s C₀.hs).comp (kpFinitePlaceTwistedCoverEquiv hζ v 0 C₀.hc C₀.ρ).toMonoidHom) →
  b = A.coverMap.comp (A.restrictIn (kpArchimedeanPlaces K)ᶜ) →
  ι₀ = (fun v =>
    let e := ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C₀.hc C₀.ρ C₀.hJ C₀.s C₀.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ v 0 C₀.hc C₀.ρ).symm).symm
    (RestrictedProduct.mulSingleMonoidHom A.liftedLevel (.inl v)).comp e.toMonoidHom) →
  let common := fun (v : HeightOneSpectrum (𝓞 K)) (X : Submodule ℂ (Lp ℂ 2 ν)) =>
      ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 C₀.hc C₀.ρ).Extension Wt)
        (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v 0 C₀.hc C₀.ρ))),
        @IsHomeomorph _ _ _ Dv.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C₀.hc C₀.ρ C₀.hJ C₀.s C₀.hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v 0 C₀.hc C₀.ρ).symm) ∧
        τt.IsIrreducible ∧ (letI := Dv.topology; IsAdmissible τt) ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (j v) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (j v) X
  ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S →
  let G := fun v : S => (kpFinitePlaceTwistedCocycle hζ v.1 0 C₀.hc C₀.ρ).Extension
  ∀ B : ∀ v : S, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 C₀.hc C₀.ρ)),
    (∀ v : S, @IsHomeomorph _ _ _ (B v).topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 C₀.hc C₀.ρ C₀.hJ C₀.s C₀.hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 C₀.hc C₀.ρ).symm)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    exact (B v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  haveI : ∀ v, SecondCountableTopology (G v) := fun v =>
    localSplit_secondCountableTopology (kpFinitePlaceTwistedCocycle hζ v.1 0 C₀.hc C₀.ρ) (B v)
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure],
    let ι := fun p : S => ι₀ p.val
    let Γ := kpPureArchimedeanSubgroup A
    letI := A.adelicTopology
    ∀ (C : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ),
    (∀ X ∈ C, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    C.Pairwise (fun X Y => X ⟂ Y) →
    let F := kpLabelSpace hν ε C d
    let π := fun a => (kpLabelAction hν ε C d a).comp b
    let H' := fun a => (kpLabelAction hν ε C d a).comp Γ.subtype
    let P := fun a => (fixedSpace (π a) (kpOutsideLevel A.liftedLevel (Set.range (selected S)))).starProjection
    ∃ (hn : ∀ a g x, ‖π a g x‖ = ‖x‖) (hc' : ∀ a p x, Continuous fun g => π a (ι p g) x)
      (hH' : ∀ a, IsContinuousRepresentation (H' a)),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Type) [TopologicalSpace M] (J₀ : ModelWithCorners ℝ E M)
      [ChartedSpace M Γ] [MeasurableSpace Γ] [BorelSpace Γ]
      (μ₀ : Measure Γ) [IsFiniteMeasureOnCompacts μ₀],
    let T := fun a (t : ManifoldTestFunction J₀ Γ) (f : ∀ p, SchwartzBruhat (G p)) =>
      let L := integratedManifoldTestAction (V := F a) J₀ (H' a) (hH' a) μ₀ t
      let N := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F a) (F := F a) L ∘L L
      kpFiniteTests (π a) ι μ (hn a) (hc' a) f (Finset.univ : Finset S).toList ∘L (N ∘L P a)
    (∀ a t f, IsTraceClass (E := F a) (T a t f)) →
  ∀ (X : Submodule ℂ (Lp ℂ 2 ν)) (hX : IsKPDiscreteAutomorphicRepresentation ν hν ε X),
    X ∈ C → (∀ v ∉ S, common v X) →
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
    let H := R.comp (kpPureArchimedeanSubgroup A).subtype
    letI : CompleteSpace X := hX.2.1.completeSpace_coe
    ∃ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    let η := restrictAction H W hW.2.2.1
    (∀ g x y, ⟪η g x, η g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible η ∧
    ∃ hη : IsContinuousRepresentation η,
    ∀ (U : S → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
    (τ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (τ p)),
    (∀ p, IsKPL2RightTranslationIsotypic ν hν (τ p)
      (j p.1) X ∧ (τ p).IsIrreducible) →
    ∀ t : ManifoldTestFunction J₀ Γ,
    let Y := integratedManifoldTestAction (V := W) J₀ η hη μ₀ t
    let Q := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := W) (F := W) Y ∘L Y
    IsTraceClass (E := W) Q ∧ ∀ a f,
      kpDiscreteTraceWeight C (kpLabelExtension hν ε C d a (T a t f)) X =
        if d X = a then
          (∏ p, Character.distribution (μ p) (τ p) (ha p) (f p)) * operatorTrace (E := W) Q
        else 0 := by
  obtain ⟨u, rfl⟩ := hr
  intro A ε ν hν hfin V hV τ j b ι₀ hj hb hi
  subst j b ι₀
  let := C₀.topology
  have := C₀.group
  exact kpPacketLabelWeight K n hζ u 0 C₀.hc C₀.ρ C₀.J C₀.hJ C₀.s C₀.hs C₀.hcoeff
    C₀.hTor C₀.levels C₀.proj ν hν hfin ε C₀.ε.property V hV

section Coordinates

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)

private theorem adelic_coordinate :
    (fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs) =
      (fun v => (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ
        C.s C.hs).comp (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ).toMonoidHom) := rfl

private theorem finite_coordinate :
    C.traceFiniteMap = C.datum.coverMap.comp (C.datum.restrictIn (kpArchimedeanPlaces K)ᶜ) := rfl

private theorem reverse_coordinates {A B D H : Type} [Group A] [Group B] [Group D] [Group H]
    (i : A →* H) (φ : A ≃* B) (ψ : D ≃* B) :
    i.comp (ψ.trans φ.symm).toMonoidHom = i.comp (φ.trans ψ.symm).symm.toMonoidHom := rfl

private theorem local_coordinate :
    C.traceFiniteInclusion = (fun v =>
      let e := ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C.hc C.ρ C.hJ C.s C.hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ).symm).symm
      (RestrictedProduct.mulSingleMonoidHom C.datum.liftedLevel (.inl v)).comp e.toMonoidHom) := by
  funext v
  exact reverse_coordinates (RestrictedProduct.mulSingleMonoidHom C.datum.liftedLevel (.inl v))
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ)

end Coordinates

theorem kpCoverPacketWords : KPCoverPacketWordsStatement := by
  intro K _ _ _ n _ hζ C Γ ν hν hfin hne Y hY
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  refine (kpCentralLabelTrace K n hζ C).elim fun E h => h.elim fun e₁ h =>
    h.elim fun e₂ h => h.elim fun e₃ h => h.elim fun e₄ h => ?_
  have ht := h.2
  have hLie := h.1
  refine (weight_pos C ⟨1, rfl⟩ ν hν Y hY
    (fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs)
    C.traceFiniteMap C.traceFiniteInclusion (adelic_coordinate C) (finite_coordinate C)
    (local_coordinate C)).elim fun V₁ hweight => ?_
  refine (finite_exceptions (C.eventually_tameFixed hν Y hY)).elim fun V₂ hgood => ?_
  refine ⟨E, e₁, e₂, e₃, e₄, hLie, V₁ ∪ V₂, ?_⟩
  intro V hV W σ₀
  have h₁ : V₁ ⊆ V := Finset.Subset.trans Finset.subset_union_left hV
  have h₂ : V₂ ⊆ V := Finset.Subset.trans Finset.subset_union_right hV
  choose hv hfix using fun w : W => hgood w.val (fun h => w.property (h₂ h))
  refine ⟨hv, hfix, ?_⟩
  intro G S tg htg t₂ sc ms bs μ hμ F ϖ q j hc U hU f π t common
  refine (kpTamePacketExpansion K n hζ C V hv hν μ Y hY hfix).elim fun z h => ?_
  have hz := h.1
  have hpack := h.2
  refine ⟨z, hz, ?_⟩
  intro Ω packet A hA ho hs
  refine (hpack Ω A hA ho hs).elim fun B hb => ?_
  have hAB := hb.1
  have hB := hb.2.1
  have horth := hb.2.2.1
  have hd := hb.2.2.2.1
  have hexp := hb.2.2.2.2
  refine ⟨B, hAB, hB, horth, hd, ?_⟩
  intro d hl B' R ρ σ U₀ ι τ G₀ D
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
  intro μ₀ _
  refine (hweight V h₁ D (fun v => C.isHomeomorph_twisted v.val (D v))
    μ₀ B' d (fun X hX => hB X hX.1) (horth.mono (fun _ h => h.1))).elim fun hn h =>
    h.elim fun hc₀ h => h.elim fun hσ hfac => ?_
  refine ⟨hn, hc₀, hσ, ?_⟩
  intro _ _ m _ Test Z M _ _ η ha hη
  have htrace := fun (a : ℝ) (s : Test) (k : ∀ v, SchwartzBruhat (G₀ v)) =>
    ht V hv ν hν hne Ω B d a hl D μ₀ (hn a) (hc₀ a) (hσ a) m s k
  have hw := hfac E E 𝓘(ℝ, E) m (fun a s k => (htrace a s k).1)
  have hmem (i : A) : i.val ∈ B' := ⟨hAB i.property, (hA i.property).2.1⟩
  have hterm (i : A) : ∃ p : Test → ℂ, KPManifoldTraceFactor 𝓘(ℝ, E) m p ∧
      ∀ a s k, kpDiscreteTraceWeight B (Z a s k) i.val = if d i.val = a then
        (∏ v, Character.distribution (μ₀ v) (η i v) (ha i v) (k v)) * p s else 0 := by
    have hi := (hA i.property).1
    refine (hw i.val hi (hmem i) (fun v h => (hA i.property).2.2 ⟨v, h⟩)).elim fun L h =>
      h.elim fun hL h => ?_
    let : CompleteSpace i.val := hi.2.1.completeSpace_coe
    let : CompleteSpace L := hL.2.1.completeSpace_coe
    exact joint_factor (E := E) (H := L) m (d i.val)
      (fun k : ∀ v, SchwartzBruhat (G₀ v) =>
        ∏ v, Character.distribution (μ₀ v) (η i v) (ha i v) (k v))
      (fun a s k => kpDiscreteTraceWeight B (Z a s k) i.val)
      (fun a s k => kpDiscreteTraceWeight B' (Z a s k) i.val)
      (fun a s k => (htrace a s k).2.2.2.2.2.2 i.val (hmem i))
      h.2.2.choose h.1 h.2.1 (h.2.2.choose_spec (M i) (η i) (ha i) (hη i))
  choose p hp hp' using hterm
  refine ⟨p, hp, ?_⟩
  intro a s k T b
  have h := (htrace a s k).2
  have hx := hexp T ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩ h.2.2.2.1
  exact ⟨h.1, hx.1, hx.2, fun i => hp' i a s k⟩

end Langlands.KazhdanPatterson
