import Langlands.Covering.KazhdanPatterson.KPSeparateFibreAssembly
import Langlands.Covering.KazhdanPatterson.KPJoinedFactors
import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
import Langlands.Covering.KazhdanPatterson.KPTraceWeightFamily
import Langlands.Covering.KazhdanPatterson.KPWordTraceComparisonStatement

/-! # From individual finite character sums to simultaneous spectral expansion -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis _root_.MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.Unramified Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals

open Langlands.Analysis Langlands.QuotientIntegration
open scoped _root_.InnerProductSpace

namespace KPTraceCoverData

private theorem countable_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SecondCountableTopology H] {B : Set (Submodule ℂ H)} (hne : ∀ X ∈ B, X ≠ ⊥)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) : Countable B := by
  choose x hx hx0 using fun X : B => Submodule.exists_mem_ne_zero_of_ne_bot (hne X X.property)
  let U (X : B) := Metric.ball (x X) (‖x X‖ / 2)
  have hdis : Pairwise fun X Y => Disjoint (U X) (U Y) := by
    intro X Y hxy
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := norm_sub_sq (𝕜 := ℂ) (x X) (x Y)
    rw [(ho X.property Y.property (fun he => hxy (Subtype.ext he))).inner_eq (hx X) (hx Y),
      map_zero] at h
    nlinarith [norm_nonneg (x X - x Y),sq_nonneg (‖x X‖ - ‖x Y‖)]
  exact hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun X => ⟨x X,Metric.mem_ball_self (half_pos (norm_pos_iff.mpr (hx0 X)))⟩)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
open _root_.AlgebraicGeometry _root_.Topology Langlands.GroupScheme

private local instance : LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

/-- Countability of the irreducible summands in the given orthogonal family. -/
theorem countable_summands :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
      (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
      B.Pairwise (fun X Y => X ⟂ Y) → B.Countable := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hfin B hB ho
  let : BorelSpace Q := ⟨rfl⟩
  let := (cov).secondCountableTopology
  let := (leftQuotient_isOpenQuotientMap Δ).secondCountableTopology
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace.CountablyGenerated Q := inferInstance
  let : SecondCountableTopology (Lp ℂ 2 ν) := Lp.SecondCountableTopology
  let : Countable B := countable_orthogonal (fun X h => (hB X h).2.1) ho
  exact Set.countable_coe_iff.mp this

end KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ}
  {e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion}
  {V : Finset (Global.FinitePlace K)}

/-- Equality of good-place parameters identifies the underlying operator realization. -/
theorem KPSphericalCuspidalFamily.realization_eq_of_parameters_eq
    {i j : KPSphericalCuspidalFamily n r e V} (h : i.parameters = j.parameters) :
    i.val.1 = j.val.1 := by
  have hi : i.linearIndex = j.linearIndex := by
    apply kpLinearIndex_injective K r
    simpa only [datum, IsobaricData.ofCuspidal, Multiset.singleton_inj, linearIndex] using
      (datum_eq_iff i j).mpr h
  exact congrArg Subtype.val hi

/-- Finite character comparison, separately on each spherical lift fibre. -/
def KPSeparateCharacterComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (hr : 0 < r) (c : ℤ)
    (h1 : KPMezoAssumptionOne n (r + 1) c) (C : KPTraceCoverData hζ (r+1) c)
    (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
    (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm),
    (∀ p (x : K), e p (algebraMap K (FiniteCompletion K p) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K p).Completion x) →
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 →
    ∀ [IsFiniteMeasure ν],
  ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
  ∀ (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ))),
    (∀ v : V, @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c C.hc C.ρ C.hJ C.s C.hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 c C.hc C.ρ).symm)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    exact (D v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)],
  ∀ (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, Langlands.Analysis.IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) →
    (sSup B).topologicalClosure = Langlands.Analysis.discretePart (kpL2RightAction ν hν) →
  let I := KPSphericalCuspidalFamily n r e V
  let X := Submodule ℂ (Lp ℂ 2 ν)
  let L := C.TraceLift V e hν B
  ∀ (i : I)
      (f : ∀ v, SchwartzBruhat (G v)), (∀ v : V,
        IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property).val (f v)) →
    ∃ w : X → ℂ, Summable (fun x : {x // L i x} => w x.val) ∧
      (∀ (x : X), L i x →
        ∀ (U : V → Type) [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
          (π : ∀ v, Representation ℂ (G v) (U v)) (hπ : ∀ v, IsAdmissible (π v)),
          (∀ v : V, IsKPL2RightTranslationIsotypic ν hν (π v)
            (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c C.hc C.ρ C.hJ C.s C.hs) x ∧
              (π v).IsIrreducible) →
          w x = ∏ v, Character.distribution (μ v) (π v) (hπ v) (f v)) ∧
      ∀
        (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
        (τ : ∀ v : V, Representation ℂ
          (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
        (Wt : V → Type) [∀ v, AddCommGroup (Wt v)] [∀ v, Module ℂ (Wt v)]
        (τt : ∀ v, Representation ℂ (G v) (Wt v)),
        (∀ v : V, IsCuspidalRealizationLocalComponent i.val.1 v.1
            (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
          IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
            (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
            (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (τt v) (τ v)) →
        ∀ ht : ∀ v, IsAdmissible (τt v),
          (∑' x : {x // L i x}, w x.val) =
            ∏ v, Character.distribution (μ v) (τt v) (ht v) (f v)

private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

/-- Simultaneous expansion with a common one-dimensional factor at infinity.
Only the finite characters enter the separate comparisons. -/
theorem kpInvariantSpectralExpansion_of_separateCharacterComparison
    (h : KPSeparateCharacterComparisonStatement) : KPInvariantSpectralExpansionStatement := by
  intro K _ _ _ n _ hζ r hr c h1 hc ρ J hJ s hs hcoeff hTor top group hOpen hproj ε hε e he heK
    ν hν hne hfin
  let C : KPTraceCoverData hζ (r+1) c :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, group, hOpen, hproj, ⟨ε,hε⟩⟩
  obtain ⟨V₁,hV₁⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  refine ⟨V₁, ?_⟩
  intro V hV G D hD μ hμ B hB ho hsum I X cls p L
  have hL : KPSphericalCuspidalFamily.CompatibleFibres L := kpOutsideLiftFibre_compatible hcoeff he
  obtain ⟨d,hd⟩ := hL.exists_labels B (C.countable_summands ν hν B hB ho) (fun _ _ hx => hx.1)
  let m := leftHaarMeasure K (r+1)
  let σ : InfiniteAdelicGL K (r+1) →* (ℂ →L[ℂ] ℂ) := 1
  have hσ : IsIrreducibleUnitaryRepresentation σ := by
    refine ⟨⟨continuous_snd, fun _ _ _ => rfl⟩, inferInstance, ?_⟩
    exact fun M _ _ => IsSimpleOrder.eq_bot_or_eq_top M
  refine ⟨ArchimedeanGL.borelMeasurableSpace K (r+1),
    ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1), m, inferInstance,
    fun _ => ℂ, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => σ, fun _ => integratedKernel m σ hσ.1, fun _ => hσ,
    fun _ => integratedKernel_isIntegratedOperator m σ hσ.1, d, ?_⟩
  intro t f hf g
  choose w hw hb hl using fun i : I => hV₁ V hV D hD μ B hB ho hsum i f hf
  obtain ⟨b,l,heq,hsupp,hval⟩ := hd.assemble hL w hw t (operatorTrace (integratedKernel m σ hσ.1 g))
  refine ⟨b,l,heq,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hsupp x hx
    exact ⟨hi.1,hi.2.1⟩
  · intro i x hx U _ _ π hπ hi
    obtain ⟨j,hij,hb',-⟩ := hval i
    rw [hb' x hx, hb j x (show L j x from hL.2 i j hij ▸ hx) U π hπ hi]
  · intro i W _ _ τ Wt _ _ τt hτ ht
    obtain ⟨j,hij,-,hl'⟩ := hval i
    rw [KPSphericalCuspidalFamily.realization_eq_of_parameters_eq hij] at hτ
    change l i.datum = _
    exact hl'.trans (congrArg (fun a : ℂ => (if d (.inl i) = t then a else 0) *
      operatorTrace (integratedKernel m σ hσ.1 g)) (hl j W τ Wt τt hτ ht))

end Langlands.KazhdanPatterson
