import Langlands.Covering.KazhdanPatterson.KPAuxiliaryCellPair

/-! # Matched cell projections on both fixed types -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option quotPrecheck false
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "A" => InfiniteAdelicGL K (r+1)
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
local notation "ε" => (fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property)
open GeneralLinear.BlockShape Hecke.TestFunction BaseChange CompletionPadic
local notation "Fv" => (fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion)
local notation "I₀" => (fun v : V => (singletons (r+1)).leviCongruenceOpenSubgroup (Fv v))

variable (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
  [CompactSpace (AdeleQuotient K)]

open Automorphic Correspondence Unramified
local notation "M" => (fun v : V => GeneralLinear (r+1) (Fv v))

open Langlands.UnitaryOccurrence Langlands.TraceFormula.IsotypicTrace
open scoped _root_.InnerProductSpace
open Langlands.TraceFormula DiscreteHeckeIsolation GeneralLinearLocalChart
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance (v : V) : MeasurableSpace (M v) := borel _
local instance (v : V) : BorelSpace (M v) := ⟨rfl⟩
local instance (v : V) : T2Space (M v) := LocalFieldTopology.generalLinear_t2Space _ _
local instance (v : V) : LocallyCompactSpace (M v) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
local instance (v : V) : TotallyDisconnectedSpace (M v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
local instance (v : V) : (kpLinearCompletionHaar e he r v.val).IsHaarMeasure :=
  (kpLinearCompletionChart v.val (e v.val) (he v.val).1 (he v.val).2 r).isHaarMeasure_map
    (localHaar K r v.val)

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Local ordinary representations to be tested at `v` for the prescribed
global label, archimedean representation and finite levels. -/
def linearCellCompetitors (d : KPLinearIndex K r → ℝ) (t : ℝ)
    (π₀ : A →* (E →L[ℂ] E)) (J : ∀ v, OpenSubgroup (M v)) (v : V) :
    Set (AutomorphicObject.{0,0} (padicField v.val) r.succPNat) :=
  (fun T => kpLinearLocalObject T v.val) '' kpLinearFixedType e he V d t π₀ J

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed label, infinite type and compact levels, choose one matched
pair at each auxiliary place that supplies the local evaluations for both
weight formulas. The prescribed tests elsewhere are retained. -/
theorem exists_simultaneousCellValues (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    {W : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e W)
    (U : Finset V) (hw : ∀ v ∈ U, v.val ∉ W)
    (hv : ∀ v ∈ U, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hD : ∀ v, ∀ h : v ∈ U, D v = C.tameSplit v.val (hv v h))
    (hv' : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (π₀ : A →* (E →L[ℂ] E)) (hi : IsIrreducibleUnitaryRepresentation π₀)
    (d : KPLinearIndex K r → ℝ) (t : ℝ) (J : ∀ v, OpenSubgroup (M v))
    (hJ : ∀ v, IsCompact (J v : Set (M v))) (hI : ∀ v ∈ U, J v = I₀ v) :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ)
      (Jt : ∀ v, OpenSubgroup (G v)),
    (∀ Y ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) Y) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
    C.traceLevelSmoothing hr h1 V D m ν hν B δ t → (∀ v, IsCompact (Jt v : Set (G v))) →
    (∀ v ∈ U, (Jt v).toSubgroup = (D v).liftSubgroup (I₀ v)) →
    ∀ (μ₁ : ∀ v, Measure (G v)) [∀ v, (μ₁ v).IsHaarMeasure]
      (f₀ : ∀ v, SchwartzBruhat (M v)) (ft₀ : ∀ v, SchwartzBruhat (G v)),
    (∀ v ∉ U, f₀ v ∈ biInvariant (J v).toSubgroup (J v).toSubgroup) →
    (∀ v ∉ U, ft₀ v ∈ biInvariant (Jt v).toSubgroup (Jt v).toSubgroup) →
    ∃ (z : V → Fin (r+1) → ℂˣ) (f : ∀ v, SchwartzBruhat (M v)) (ft : ∀ v, SchwartzBruhat (G v)),
      (∀ v ∉ U, f v = f₀ v ∧ ft v = ft₀ v) ∧
      (∀ v, ∀ h : v ∈ U, C.AuxiliaryCellPair V e he v (D v) i.val.1
        (i.parameters ⟨v.val, hw v h⟩)
        (linearCellCompetitors V e he d t π₀ J v)
        (C.cellModel V D v hν '' C.coverFixedType hr h1 V D m π₀ hν B δ t Jt)
        (z v) (f v) (ft v)) ∧
      (∀ v, f v ∈ biInvariant (J v).toSubgroup (J v).toSubgroup) ∧
      (∀ v, ft v ∈ biInvariant (Jt v).toSubgroup (Jt v).toSubgroup) ∧
      KPLinearCellValues e he V d t π₀ J U (fun v => Eigenvalues.ofTuple (z v)) f ∧
      C.CoverCellValues hr h1 V D e m π₀ hν B δ t Jt U z μ₁ ft := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  intro ν hν hfin B δ Jt hB ho hd hs hJt hIt μ₁ hμ₁ f₀ ft₀ hf₀ hft₀
  let S := linearCellCompetitors V e he d t π₀ J
  let T := fun v : V => C.cellModel V D v hν '' C.coverFixedType hr h1 V D m π₀ hν B δ t Jt
  have hS : ∀ v ∈ U, (S v).Finite := fun _ _ => (finite_kpLinearFixedType e he V d t π₀ J hi hJ).image _
  have hT : ∀ v ∈ U, (T v).Finite := fun _ _ =>
    (C.finite_coverFixedType hr h1 V D m π₀ hi hv' hν B δ t Jt hB ho hd hs hJt).image _
  obtain ⟨z, f, ft, hfix, hp⟩ := C.exists_auxiliaryCellPairs V D e he hr h1 i U hw hv hD S T hS hT f₀ ft₀
  refine ⟨z, f, ft, hfix, hp, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ U
    · rw [hI v h]
      exact (hp v h).2.2.1
    rw [(hfix v h).1]
    exact hf₀ v h
  · intro v
    by_cases h : v ∈ U
    · rw [hIt v h]
      exact (hp v h).2.2.2.1
    rw [(hfix v h).2]
    exact hft₀ v h
  · intro v h
    exact (hp v h).2.2.2.2.2.2.1 (kpLinearCompletionHaar e he r v.val)
  · intro v h Y hY
    let : Fintype (rootsOfUnity n (Fv v)) := Fintype.ofFinite _
    unfold cellMass
    rw [Nat.card_eq_fintype_card]
    exact (hp v h).2.2.2.2.2.2.2 (μ₁ v) Y hY

end Langlands.KazhdanPatterson.KPTraceCoverData
