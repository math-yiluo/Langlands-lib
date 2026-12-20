import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularMatchingReductionStatement
import Langlands.Covering.KazhdanPatterson.KPCoverPacketLinearProof
import Langlands.Covering.KazhdanPatterson.KPCoverPacketDensityProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularPacketProof
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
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
  WeilHilbertSymbol.kpFinitePlaceHilbertPairing WeilHilbertSymbol.kpFinitePlaceLocalCocycle
  WeilHilbertSymbol.kpNumberFieldPlacePairing determinantTwist

private theorem spherical_of_outside {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {V : Finset (Global.FinitePlace K)}
    {P : Submodule ℂ (CanonicalL2 K 1)} {y : {v // v ∉ V} → Pair}
    (h : OutsideEigen (K := K) P y) : OutsideSpherical (K := K) V P := by
  intro w
  obtain ⟨x, hx, hn⟩ := (h w).1
  exact ⟨x.val.val, hx, fun hz => hn (Subtype.ext (Subtype.ext hz)),
    fun k => congrArg Subtype.val (x.2 k)⟩

open Langlands.HarmonicAnalysis.Distribution

/-- The regular trace comparison together with the local residual hypothesis
suffices for discrete moments of the full selected packet. -/
theorem kpRankTwoRegularMatchingReduction : KPRankTwoRegularMatchingReductionStatement := by
  intro hres hm K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor t tg hopen hproj ε hε ν hν hn hf
    D σ Ω hΩ htr central Y hY hcY common T _
  let C : KPTraceCoverData hζ 2 0 :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, t, tg, hopen, hproj, ⟨ε, hε⟩⟩
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  refine (kpCoverPacketLinear K n hζ C ν hν hn Y hY).elim fun E h => h.elim fun e₁ h =>
    h.elim fun e₂ h => h.elim fun e₃ h => h.elim fun e₄ h =>
    h.elim fun hLie h => h.elim fun ht₂ h => h.elim fun hlc h => h.elim fun hsc h => ?_
  refine h.elim fun V₁ hcov => ?_
  refine (hm K n hζ C ν hν hn Y hY Ω hΩ htr hcY E).elim fun V₂ hmatch => ?_
  let V := T ∪ (V₁ ∪ V₂)
  have h₁ : V₁ ⊆ V := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have h₂ : V₂ ⊆ V := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  refine ⟨V, Finset.subset_union_left, ?_⟩
  intro packet A hy hA horth hspan G B hB
  let W := {v // v ∉ V}
  refine (hcov V h₁).elim fun hv hc' => ?_
  let S := fun w : W => C.tameSplit w.val (hv w)
  let H := fun w : W => (kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ).Extension
  let : ∀ w, TopologicalSpace (H w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (H w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, LocallyCompactSpace (H w) := fun w => (S w).locallyCompactSpace
  let : ∀ w, MeasurableSpace (H w) := fun _ => borel _
  have : ∀ w, BorelSpace (H w) := fun _ => ⟨rfl⟩
  let μw : ∀ w, Measure (H w) := fun _ => Measure.haar
  have hμw : ∀ w, (μw w).IsHaarMeasure := fun _ => by unfold μw; infer_instance
  refine (hc'.2 μw).elim fun z hz => ?_
  refine (hz.2 Ω A (fun X hX => ⟨(hA hX).1, (hA hX).2.1, fun w => (hA hX).2.2 w.val w.property⟩)
    horth (fun X hX => hspan X ⟨hX.1, hX.2.1, fun v hv => hX.2.2 ⟨v, hv⟩⟩)).elim fun B₀ hb => ?_
  refine (hmatch V h₂ hv hc'.1 μw B₀ (hb.1 hy) hb.2.1 hb.2.2.1 hb.2.2.2.1).elim fun d hd => ?_
  let : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (B v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology _ (B v)
  intro μ hμ U aU mU π hπ hp e Test
  let : MeasurableSpace Γ := borel _
  have : BorelSpace Γ := ⟨rfl⟩
  let m : Measure Γ := Measure.haar
  have hmH : m.IsHaarMeasure := by unfold m; infer_instance
  refine (hb.2.2.2.2 d hd.1 B μ).elim fun hn₀ h => h.elim fun hc₀ h => h.elim fun hσ hf₀ => ?_
  refine (hf₀ m U π hπ hp).elim fun p hweight => ?_
  refine (hd.2.2 B hB μ hn₀ hc₀ hσ m (fun a s k => (hweight.2.2 a s k.val).1)).elim fun A₀ h =>
    h.elim fun L hl => ?_
  have : Infinite (Global.FinitePlace K) := numberField_finitePlaces_infinite K
  refine (Infinite.exists_notMem_finset V).elim fun w hw => ?_
  let i₀ : A := ⟨Y, hy⟩
  let τ₀ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
  let G₀ := fun v : V => (τ₀ v).Extension
  let j₀ := fun v : V => inl (τ₀ v)
  let e₀ := fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val
  have hg : ∀ (i : A) (v : V) a x, π i v (j₀ v a) x = (e v a : ℂ) • x := fun i v =>
    kpFinitePlace_genuine_of_isotypic hζ v.val 0 hc ρ hJ s hs hε
      (hA i.property).1 (hp i v).1 (hp i v).2
  let coeff := fun (k : Test) (i : A) =>
    ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (k.val v)
  have hpos : ∃ (k : Test) (a : A → ℕ), a i₀ ≠ 0 ∧ ∀ i, coeff k i = (a i : ℂ) := by
    let _ : ∀ v : V, Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v.val).Completion) :=
      fun _ => Fintype.ofFinite _
    obtain ⟨f, a, ha, he⟩ := exists_integral_product_test μ π hπ i₀ (fun v => (hp i₀ v).2)
    let f₀ : Test := ⟨fun v => antiGenuineProjection (j₀ v) (e₀ v) (f v), fun v a x => by
      simpa only [Units.val_inv_eq_inv_val] using
        isAntiGenuine_antiGenuineProjection (j₀ v) (e₀ v) (f v) a x⟩
    refine ⟨f₀, a, ha, fun i => Eq.trans ?_ (he i)⟩
    exact Finset.prod_congr rfl fun v _ =>
      distribution_antiGenuineProjection (μ v) (π i v) (hπ i v) (j₀ v) (e₀ v) (hg i v) (f v)
  have hdet := kpArchRegularPacket hres K n hζ C E m V A₀ hl.1 hl.2.1 hl.2.2.1 ⟨w, hw⟩
    (Submodule ℂ (Lp ℂ 2 ν)) A Test i₀ (fun i => i.val) z (z Y) hz.1
    (fun i => d i.val) coeff (fun i b => p i b) hweight.1 hpos
  refine (hdet ?_ (by with_reducible exact L) ?_).elim fun R hr => ?_
  · intro a k
    refine hd.2.1.elim fun F h => h.elim fun f₁ h => h.elim fun f₂ h => h.elim fun f₃ h =>
      h.elim fun f₄ h => h.elim fun hLF hf' => ?_
    let B' := {X ∈ B₀ | HasKPCentralAction ν hν Ω X}
    let ρ' := (kpLabelAction hν C.ε.val B' d a).comp C.traceFiniteMap
    let ι := fun v : V => C.traceFiniteInclusion v.val
    let S' := kpFiniteTests ρ' ι μ (hn₀ a) (hc₀ a) k.val (Finset.univ : Finset V).toList
    let T' := (fixedSpace ρ' (kpOutsideLevel C.datum.liftedLevel (Set.range (selected V)))).starProjection
    have hden := kpCoverPacketDensity_of_central K n hζ C F hf'.1 ν hν B₀ d hf'.2 a B'
      (fun _ hx => hx.1) (hσ a) S' T' E m A (fun i => i.val) (coeff k) p hweight.2.1
    refine (hden ?_).elim fun Θ hΘ => ⟨Θ, hΘ.1, fun b _ => hΘ.2 b⟩
    intro b
    have h := hweight.2.2 a b k.val
    exact ⟨h.1, h.2.2.2⟩
  · intro a k b g hbg
    have h₃ := hl.2.2.2.1 a k b g hbg
    have h₄ := (hweight.2.2 a b k.val).2
    exact ⟨h₃.1, h₃.2.1, _, _, h₄.1, h₄.2.1, h₄.2.2.1, h₃.2.2⟩
  refine hr.2.2.2.2.1.elim fun k h => h.elim fun b h => h.elim fun g hpos' => ?_
  refine (hl.2.2.2.2 R hr.1 (spherical_of_outside (K := K) (V := V) hr.2.1)
    ⟨d i₀.val, k, b, g, hpos'⟩).elim fun b h => h.elim fun u h => h.elim fun Q h =>
      h.elim fun M h => h.elim fun aM h => h.elim fun mM h => h.elim fun δ h =>
      h.elim fun hδ h => ?_
  refine ⟨Unit, hr.2.2.2.1, fun _ => M, fun _ => aM, fun _ => mM, fun _ => δ, fun _ => hδ,
    fun _ => h.2.2.1, ?_⟩
  exact hr.2.2.2.2.2 b u (fun k => ∏ v, Character.distribution (μ v) (δ v) (hδ v) (k.val v))
    Q h.1 h.2.1 h.2.2.2

end Langlands.KazhdanPatterson
