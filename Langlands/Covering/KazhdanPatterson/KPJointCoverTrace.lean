import Langlands.Covering.KazhdanPatterson.KPJointCoverTame
import Langlands.TraceFormula.IsotypicHeckeFactorization

/-! # Global convolution formula for the genuine level trace -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "W" => {v : FinitePlace K // v ∉ V}
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
local notation "Q" => fun w : W => (LocalFieldData.ofInstances
  (HeightOneSpectrum.adicAbv K w.val).Completion).residueCardinality

/-- The word-dependent factor removing the square roots of the residue cardinalities. -/
def jointMomentScale (l : List (W × ℕ × ℤ)) : ℂ := tameScale Q l

theorem jointMomentScale_ne_zero (l : List (W × ℕ × ℤ)) : jointMomentScale V l ≠ 0 := by
  unfold jointMomentScale tameScale
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have hq : 0 < (Q) a.1 := Nat.zero_lt_of_lt (LocalFieldData.ofInstances
      (HeightOneSpectrum.adicAbv K a.1.val).Completion).residueCardinality_gt_one
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.2 (Nat.cast_pos.mpr hq)).ne'))) ih

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)

theorem genuineLevelTrace_word {A : V → Type} [∀ p, Group (A p)] [∀ p, TopologicalSpace (A p)]
    [∀ p, IsTopologicalGroup (A p)] [∀ p, MeasurableSpace (A p)] [∀ p, BorelSpace (A p)]
    [∀ p, SecondCountableTopology (A p)] (ρ : ∀ p, Measure (A p)) [∀ p, (ρ p).IsHaarMeasure]
    (ι : ∀ p, A p →* (D).cocycle.Extension) (hι : ∀ p x, Continuous fun g => kpL2RightAction ν hν (ι p g) x)
    (B : H →L[ℂ] H) (u : ∀ p, SchwartzBruhat (A p)) (l : List (W × ℕ × ℤ)) :
    C.genuineLevelTrace V hv hν ρ ι hι B u l = jointMomentScale V l *
      operatorTrace (C.jointTameOperator hν hv (tameLetters l) * kpDiscreteTestProduct hν ρ ι hι
        (kpGenuineOutsideCompression hν C.ε.val j₀ (C.outsideLevel V hv) B) u) := rfl

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable (hV : V.Nonempty)
    [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]

local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((σ) v) (S v)
local notation "hc" => fun v : V => C.continuous_twisted_orbit v.val (S v) ν hν hfin
local notation "F" => fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion
variable [β.IsHaarMeasure]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
    {he : Even n} (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
    (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
    (ha : Integrable (jointTransfer T a) β)
local notation "A₀" => C.genuineArchKernel hν β (jointTransfer T a) ha
local notation "d" => C.jointCoverNormalization V β hv hV S η m α μ

/-- The full genuine level trace is the trace of the inserted global convolution on
 genuine discrete input, with a Haar comparison factor and the residue normalization. -/
theorem genuineLevelTrace_global (hca : Continuous a) (hka : HasCompactSupport a)
    (f : ∀ v : V, SchwartzBruhat ((F) v)) (l : List (W × ℕ × ℤ)) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ u : ∀ v : V, SchwartzBruhat ((G) v),
    let t := kpJointFiniteCover C V (fun v => u v)
    let k := kpJointFullCoverTest T a (C.jointTameTest hv (tameLetters l) t)
    kpJointFiniteData C (kpJointFiniteLinear V (fun v => f v)) t →
    ∀ (hk : Continuous k) (hK : HasCompactSupport k),
    C.genuineLevelTrace (A := G) V hv hν m j hc A₀ u l = jointMomentScale V l *
      (d * operatorTrace (C.jointCoverDiscrete hν (C.jointCoverOperator hν α μ hk hK))) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  intro u t k h hk hK
  have hs := kpJointFiniteSchwartz_of_selected C V hv S f u
  have ht := kpJointFiniteUnits.selected C V (fun v => f v) (fun v => u v)
  obtain ⟨hc₀,hK₀⟩ := (ht.full T h hs hca hka).2
  have hp := C.jointCoverOperator_selected hν V β hv hV S η m α μ T a ha f u h hc₀ hK₀
  have hw := C.jointTameOperator_word hν hv (tameLetters l) α μ hc₀ hK₀ h hk hK
  rw [C.genuineLevelTrace_word hν V hv, hp, mul_smul_comm, operatorTrace_smul_any]
  unfold jointCoverDiscrete
  rw [← mul_assoc (C.jointTameOperator hν hv (tameLetters l)), hw]

end Langlands.KazhdanPatterson.KPTraceCoverData
