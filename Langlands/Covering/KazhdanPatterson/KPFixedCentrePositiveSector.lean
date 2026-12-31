import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveExtraction
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveTensor
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveCover
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCommonSector

/-! # A positive common coefficient in the comparison of finite traces -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace Langlands.KazhdanPatterson

theorem IsKPPositiveWeight.scale {p q : ℂ} (hp : IsKPPositiveWeight p)
    (hq : IsKPPositiveWeight q) : IsKPPositiveScale p q := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  exact IsKPPositiveScale.ofReal ha hb

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "σ" => C.rationalLift
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
variable {S₀ : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ S₀}
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
open GeneralLinear.Iwasawa (IsUniformizingElement)
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open ArchimedeanGL HarmonicAnalysis
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "place₀" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "E" => fun v : S₀ => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
variable [∀ v : S₀, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, T2Space (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
section Fibre
variable [∀ v : S₀, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, MeasurableSpace (HeightOneSpectrum.adicAbv K v.val).Completionˣ]
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _

/-- One positive scalar multiplies all the natural multiplicities across the auxiliary choices. -/
def PositiveFinitePowerSum (ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ)
    (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v)))
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    (A : (∀ v, SchwartzBruhat ((G) v)) → ℂ) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient D σ)} (_ : IsKPQuotientRightInvariant D σ ν)
      {J : Type} (_ : J → Submodule ℂ (Lp ℂ 2 ν)), Prop := by
  let := C.topology
  intro ν hν J X
  exact ∃ (z : ℂ) (l : J → ℕ), IsKPPositiveWeight z ∧ ∀ (i j : S₀) (d : C.EllipticFamily i.val j.val ω μZ μZt),
    HasSum (fun i => (l i : ℂ) * (z * C.isotypicProduct μc hν (X i) (fun v => (d.val v).ft)))
      (A (fun v => (d.val v).f))

variable [CompactSpace (AdeleQuotient K)] [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]

/-- Use the disjoint union of all the test families in a single
extraction of the nonzero archimedean spectral value. -/
theorem MatchedPowers.positiveFiniteSum [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    (S : KPLinearIndex K r) (hχ : S.val.HasCentralCharacter χ)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (horb : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z)
    {ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ} {μZ : ∀ v, Measure ((F) v)ˣ}
    {μZt : ∀ v, Measure (Subgroup.center ((E) v))}
    {a l : S₀ → ℝ≥0} (ha : ∀ v v₀ v₁, C.SelectedScales v₀ v₁ m p ξ η₀ ω μZ μZt v (a v) (l v))
    {β : Measure (R)} {g : ℕ → SmoothCompactKernel K (r+1)}
    {f : ℕ → ∀ w : V, (L) w → ℂ} {U : ℕ → ∀ w : V, B w → ℂ} {x y : ℝ}
    (hp : C.MatchedPowers S β m p ξ η₀ μᵥ g f U x y)
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    {A : (∀ v, SchwartzBruhat ((G) v)) → ℂ} {j k : ℂ}
    (hj : IsKPPositiveWeight j) (hk : IsKPPositiveWeight k) (hj' : KPTraceLinearWeight α b S₀ m a n S χ ν w A j) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
      [BorelSpace (R)] [β.IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → ∀ [hfin : IsFiniteMeasure δ] {μG : Measure M} [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
    μG.map P = μG₀ →
    hΔ.WeightFormula C α t μG ρ ψ z β m p μc l k →
    let G₀ := fun w : W => ((σ₀) w).Extension
    let S₁ := fun w : W => C.tameSplit w.val (hv w)
    let topG : ∀ w, TopologicalSpace (G₀ w) := fun w => (S₁ w).topology
    let _tg : ∀ w, IsTopologicalGroup (G₀ w) := fun w => (S₁ w).isTopologicalGroup
    let _t₂ : ∀ w, T2Space (G₀ w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S₁ w).t2Space
    let _sc : ∀ w, SecondCountableTopology (G₀ w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S₁ w)
    let ms : ∀ w, MeasurableSpace (G₀ w) := fun _ => borel _
    let _bs : ∀ w, BorelSpace (G₀ w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G₀ w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    let π := kpL2RightAction δ hδ
    ∀ {𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))},
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation π X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart π →
    let idx := kpTraceLinearIndex.of_fixed S.val S.property hs
    let J := hΔ.fiber C idx hδ μt ϖ 𝓑
    C.PositiveFinitePowerSum ω μZ μZt μc A hδ (fun i : J => i.val.val.val) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ hk'
    G₀ S₁ topG tg t₂ sc ms bs μt hμt ϖ hϖ π 𝓑 hi ho hd idx J
  let X := fun i : J => i.val.val.val
  have hX : ∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i) :=
    fun i => i.val.val.property.2.1
  let I := Σ i j : S₀, C.EllipticFamily i.val j.val ω μZ μZt
  let u := fun d : I => A (fun v => (d.2.2.val v).f)
  let v := fun (d : I) (i : J) => C.isotypicProduct μc hδ (X i) (fun y => (d.2.2.val y).ft)
  suffices hh : C.PowerCompressions β S g U hδ 𝓑 X hX u v j k by
    obtain ⟨z',m',hz',hc'⟩ := PowerCompressions.extract_positive hh hp.1 hp.2.1 hj.ne_zero (hj.scale hk)
    exact ⟨z',m',IsKPPositiveWeight.real hz',fun i j d => hc' ⟨i,j,d⟩⟩
  rintro ⟨i₀,i₁,d⟩ q
  obtain ⟨f',U',hsel,he,he',hg,hU⟩ := hp.fill C hΔ (fun v => ha v i₀.val i₁.val)
    i₀.property i₁.property q d.val d.property
  obtain ⟨hm,hl,hc⟩ := h.assembleCorrected C hχ hs hΔ hsel
  have hu := hsel.2.2.1
  obtain ⟨P₀,T,hP,hT,hsum⟩ := h.isolateCorrected C μᵥ hl hc idx hm horb hr hΔ hu hw hδ hn
    hμ μt ϖ hϖ hi ho hd
  obtain ⟨_,ht,hlocal⟩ := hm.1
  have hfac := ht.assemble C (h.averages C) hlocal
  obtain ⟨hF,hK,_⟩ := h.2.2.2.2.2 f' U' hfac
  have hlin := hj' hfac.1 hfac.2.1 hfac.2.2.1 hl (g (2*q+1)) (fun y => (d.val y).f)
    he (fun y hy => (hu ⟨y,hy⟩).1) hg hF hK hP
  refine ⟨U',T,hU,?_,?_⟩
  · change CompressionSum 𝓑 X T 1 (linearClassWeight P₀ (kpLinearClass S)) at hsum
    rw [hlin] at hsum
    exact hsum
  · intro i z₀ hz₀
    exact hk' hδ i.val.val i.property hfac hu (fun y => (d.val y).ft) he' hz₀ T hT

end Fibre

open private centre_lc from Langlands.Covering.KazhdanPatterson.KPTraceComparisonReduction
open scoped _root_.InnerProductSpace
variable [CompactSpace (AdeleQuotient K)]
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _
private local instance (v : S₀) : BorelSpace ((G) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((E) v) := borel _
private local instance (v : S₀) : BorelSpace ((E) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : S₀) : TotallyDisconnectedSpace ((G) v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
open Langlands.Classification (HasScalarCharacter)
variable {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]

/-- All distinct auxiliary pairs share the models, multiplicities and positive scalar. -/
def HasPositiveSectorComparison (Ω : Z →* ℂˣ)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r)
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ)
    (μL : ∀ v, Measure ((G) v)) [∀ v, (μL v).IsHaarMeasure]
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v))) :
    letI := C.topology
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (_ : IsKPQuotientRightInvariant D σ δ),
    Set (Submodule ℂ (Lp ℂ 2 δ)) → Prop := by
  let := C.topology
  intro δ hδ 𝓑
  let Test := fun v₀ v₁ (v : S₀) => KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
    (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μZ v) (μZt v) (ω v)
    (v.1 = v₀) (v.1 = v₁)
  exact ∃ (J : Type) (X : J ↪ 𝓑) (m : J → ℕ) (z : ℂ), IsKPPositiveWeight z ∧
    (∀ j, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X j).val ∧
      HasKPCentralAction δ hδ Ω (X j).val ∧ C.LiftsOutside e S hδ S₀ (X j).val) ∧
    ∃ (U : J → S₀ → Type) (_ : ∀ j v, AddCommGroup (U j v)) (_ : ∀ j v, Module ℂ (U j v))
      (π : ∀ j v, Representation ℂ ((E) v) (U j v)) (hπ : ∀ j v, IsAdmissible (π j v)),
      (∀ j v, IsKPL2RightTranslationIsotypic δ hδ (π j v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs) (X j).val ∧
        (π j v).IsIrreducible) ∧
      ∀ a b : S₀, a ≠ b → ∀ d : ∀ v, Test a.val b.val v, HasSum (fun i : Σ j, Fin (m j) =>
        z * ∏ v, Character.distribution (μc v) (π i.1 v) (hπ i.1 v) (d v).ft)
        (∏ v, Character.distribution (μL v) (τ v) (hτ v) (d v).f)

/-- Choose all the local isotypic models before specializing the auxiliary
places. Isotypic traces identify them with the models from replacement. -/
theorem positiveSectorComparison (hr : 0 < r)
    (S : KPLinearIndex K r) (hpw : C.HasMatchedSourcePowers S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (hχ : S.val.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion u)
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ) (hcomp : TraceComponents S e τ ω)
    (μL : ∀ v, Measure ((G) v)) [∀ v, (μL v).IsHaarMeasure]
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    (μZ : ∀ v, Measure ((F) v)ˣ) [∀ v, (μZ v).IsHaarMeasure]
    (μZt : ∀ v, Measure (Subgroup.center ((E) v))) [∀ v, (μZt v).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → IsFiniteMeasure δ →
    (∀ v : S₀, IsHomeomorph (C.traceLocalEquiv v.val).symm) →
    ∀ (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) →
    C.HasPositiveSectorComparison Ω e S.val τ hτ ω μL μc μZ μZt hδ 𝓑 := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro δ hδ hδn hfin htop 𝓑 hi ho hd
  obtain ⟨ht₂,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  let : LocallyCompactSpace (Subgroup.center H) := centre_lc
  let : LocallyCompactSpace (Subgroup.center M) := centre_lc
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨hδ₀,hδ₀'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨μG,hμG,hμG',hmap⟩ := C.exists_projectionMeasure (μG₀)
  let : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w)) := fun _ => borel _
  let : ∀ w : V, BorelSpace (Subgroup.center ((L) w)) := fun _ => ⟨rfl⟩
  let : ∀ w : V, MeasurableSpace (B w) := fun _ => borel _
  let : ∀ w : V, BorelSpace (B w) := fun _ => ⟨rfl⟩
  let : ∀ w : V, MeasurableSpace (Subgroup.center (B w)) := fun _ => borel _
  let : ∀ w : V, BorelSpace (Subgroup.center (B w)) := fun _ => ⟨rfl⟩
  let α : Measure ℝ≥0ˣ := Measure.haar
  let ν : Measure (Subgroup.center H) := Measure.haar
  let ρ : Measure (Subgroup.center M) := Measure.haar
  obtain ⟨m,p,b,t,hm,hp,hb,ht,hreal⟩ := C.exists_positivePlaceTensor α ν ρ
  obtain ⟨ψ,ξ,η₀,hplace,h⟩ := hreal χ Ω hΩ (centralIdeleCharacter_positive_of_splitCentre hχ S.property)
  let : Fintype ↥(kpArchimedeanPlaces K) := (Set.finite_range Sum.inr).fintype
  let : MeasurableSpace (R) := borel _
  let : BorelSpace (R) := ⟨rfl⟩
  obtain ⟨μᵥ,β,g,f,U,x,y,hμ,hβ,hpow⟩ := hpw χ Ω hχ hΩ ξ η₀ hplace m p
  obtain ⟨w,z,hw⟩ := C.exists_cutoffs (Nat.succ_ne_zero r) δ hδ hδn hfin
  obtain ⟨T₀,δ₀,hΔ⟩ := h.exists_correctedPlaces C hχ hn hs
  have hω (v : S₀) := (hcomp v).2.1.scalar_eq_place v.val hχ (hcomp v).2.2 (he v.val).2 (heK v.val)
  obtain ⟨a,l,ha⟩ := h.exists_commonScales C ω hω htop μZ μZt
  obtain ⟨j,hj,hj'⟩ := exists_positiveKPTraceLinearWeight α b S₀ m a μL n (IsKPPositiveWeight.real hb) (fun v => (ha v v.val v.val).1) S hχ
    (h.rational C).1 ν hw.1 hs e (fun v => (he v).1) heK U₀ τ hτ (fun v => (hcomp v).1)
    (fun v => (hcomp v).2.1)
  obtain ⟨k,hk,hk'⟩ := hΔ.exists_positiveWeightFormula C h (IsKPPositiveWeight.real ht) hw μG β μc l (fun v => (ha v v.val v.val).2.1) htop
  have hv (v : W) : (place₀) v ∈ tame := hn v.val v.property
  let G₀ := fun v : W => ((σ₀) v).Extension
  let S₁ := fun v : W => C.tameSplit v.val (hv v)
  let : ∀ v, TopologicalSpace (G₀ v) := fun v => (S₁ v).topology
  have : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (S₁ v).isTopologicalGroup
  have : ∀ v, LocallyCompactSpace (G₀ v) := fun v => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K v.val).Completion (r+1)
    exact (S₁ v).locallyCompactSpace
  let : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
  let μt : ∀ v, Measure (G₀ v) := fun _ => Measure.haar
  have : ∀ v, (μt v).IsHaarMeasure := fun _ => by unfold μt; infer_instance
  have hgen (v : W) : ∃ ϖ : (HeightOneSpectrum.adicAbv K v.val).Completionˣ,
      IsUniformizingElement (ValuativeRel.valuation _) ϖ ∧
      HasKPStandardGenerators (HeightOneSpectrum.adicAbv K v.val).Completion r ϖ := by
    have : CharZero (HeightOneSpectrum.adicAbv K v.val).Completion :=
      charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K v.val).Completion).injective
    exact exists_kpStandardGenerators _ r
  choose ϖ hϖ hg using hgen
  let idx := kpTraceLinearIndex.of_fixed S.val S.property hs
  let J := hΔ.fiber C idx hδ μt ϖ 𝓑
  have hlift := hΔ.lift_on_fiber C e S.val idx rfl he heK S.property hχ h.1 hδ μt ϖ hϖ hg 𝓑
  let X : J ↪ 𝓑 := ⟨fun i => ⟨i.val.val.val,i.val.val.property.1⟩,by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : 𝓑 => x.val) hij⟩
  have hX (i : J) : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i).val :=
    i.val.val.property.2.1
  obtain ⟨q,mult,hq,hsum⟩ := hpow.positiveFiniteSum C h μᵥ S hχ hs kpSphericalOrbitalTransfer
    (Nat.succ_le_succ hr) hΔ hw ha μc hj hk hj' hδ hδn hmap hk' μt ϖ hϖ hi ho hd
  refine ⟨J,X,mult,q,hq,fun i => ⟨hX i,i.property,fun v => hlift i v.val v.property⟩,?_⟩
  choose U gU mU ρ' hρ using fun j (v : S₀) =>
    C.exists_finiteTraceModel v.val (htop v) δ hδ hfin (X j).val (hX j)
  refine ⟨U,gU,mU,ρ',fun j v => (hρ j v).1,fun j v => (hρ j v).2,?_⟩
  intro i₀ i₁ hne d
  have hu : i₀.val ≠ i₁.val := fun h => hne (Subtype.ext h)
  obtain ⟨U',a',b',π,hπ,hmod,hcomp'⟩ := C.comparison_of_isotypic hu mult hq.ne_zero τ hτ
    (fun v => (hcomp v).1) ω δ hδ hfin (fun j => (X j).val) hX htop μL μc μZ μZt
    (fun d hd' => hsum i₀ i₁ ⟨d,hd'⟩)
  obtain ⟨hsd,hed⟩ := hcomp' d
  rw [hed]
  apply (hsd.hasSum.mul_left q).congr_fun
  intro i
  apply congrArg (q * ·)
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← kpIsotypicCharacter_eq (μc v) (hπ i.1 v) (hmod i.1 v).1 (hmod i.1 v).2,
    kpIsotypicCharacter_eq (μc v) (hρ i.1 v).1 (hρ i.1 v).2.1 (hρ i.1 v).2.2]

end KPTraceCoverData
end Langlands.KazhdanPatterson
