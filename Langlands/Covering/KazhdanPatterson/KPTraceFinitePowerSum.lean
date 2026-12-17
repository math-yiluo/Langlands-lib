import Langlands.Covering.KazhdanPatterson.KPTraceMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTraceLinearWeight
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedDistribution
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedLift

/-! # Finite comparison from matched powers and the corrected trace formula -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
namespace Langlands.KazhdanPatterson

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
variable {v₀ v₁ : Global.FinitePlace K}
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
  [∀ v : S₀, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, MeasurableSpace (HeightOneSpectrum.adicAbv K v.val).Completionˣ]
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _

/-- Families with elliptic support at every selected place. -/
abbrev EllipticFamily (v₀ v₁ : Global.FinitePlace K) (ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ)
    (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v))) :=
  {d : ∀ v : S₀, KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μZ v) (μZt v) (ω v)
      (v.1 = v₀) (v.1 = v₁) // ∀ v, (d v).HasEllipticSupport}

/-- One scalar and one multiplicity function work for every elliptically
supported family on the selected set. -/
def FinitePowerSum (v₀ v₁ : Global.FinitePlace K) (ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ)
    (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v)))
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    (A : (∀ v, SchwartzBruhat ((G) v)) → ℂ) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient D σ)} (_ : IsKPQuotientRightInvariant D σ ν)
      {J : Type} (_ : J → Submodule ℂ (Lp ℂ 2 ν)), Prop := by
  let := C.topology
  intro ν hν J X
  exact ∃ (z : ℂ) (l : J → ℕ), z ≠ 0 ∧ ∀ d : C.EllipticFamily v₀ v₁ ω μZ μZt,
    HasSum (fun i => (l i : ℂ) * (z * C.isotypicProduct μc hν (X i) (fun v => (d.val v).ft)))
      (A (fun v => (d.val v).f))

variable [CompactSpace (AdeleQuotient K)] [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]

/-- Isolate each completed tensor on the corrected central fibre, apply the
two weight formulas, and extract the finite comparison by uniqueness of powers. -/
theorem MatchedPowers.finiteSum [MeasurableSpace H] [MeasurableSpace M]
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
    (h₀ : v₀ ∈ S₀) (h₁ : v₁ ∈ S₀)
    {ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ} {μZ : ∀ v, Measure ((F) v)ˣ}
    {μZt : ∀ v, Measure (Subgroup.center ((E) v))}
    {a l : S₀ → ℝ≥0} (ha : ∀ v, C.SelectedScales v₀ v₁ m p ξ η₀ ω μZ μZt v (a v) (l v))
    {β : Measure (R)} {g : ℕ → SmoothCompactKernel K (r+1)}
    {f : ℕ → ∀ w : V, (L) w → ℂ} {U : ℕ → ∀ w : V, B w → ℂ} {x y : ℝ}
    (hp : C.MatchedPowers S β m p ξ η₀ μᵥ g f U x y)
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    {A : (∀ v, SchwartzBruhat ((G) v)) → ℂ} {j k : ℂ}
    (hj : j ≠ 0) (hk : k ≠ 0) (hj' : KPTraceLinearWeight α b S₀ m a n S χ ν w A j) :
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
    C.FinitePowerSum v₀ v₁ ω μZ μZt μc A hδ (fun i : J => i.val.val.val) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ hk'
    G₀ S₁ topG tg t₂ sc ms bs μt hμt ϖ hϖ π 𝓑 hi ho hd idx J
  let X := fun i : J => i.val.val.val
  have hX : ∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i) :=
    fun i => i.val.val.property.2.1
  let I := C.EllipticFamily v₀ v₁ ω μZ μZt
  let u := fun d : I => A (fun v => (d.val v).f)
  let v := fun (d : I) (i : J) => C.isotypicProduct μc hδ (X i) (fun y => (d.val y).ft)
  suffices C.PowerCompressions β S g U hδ 𝓑 X hX u v j k from
    PowerCompressions.extract this hp.1 hp.2.1 hj hk
  intro d q
  obtain ⟨f',U',hsel,he,he',hg,hU⟩ := hp.fill C hΔ ha h₀ h₁ q d.val d.property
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

end KPTraceCoverData
end Langlands.KazhdanPatterson
