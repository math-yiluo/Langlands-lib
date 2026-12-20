import Langlands.Covering.KazhdanPatterson.KPJointCoverContinuous
import Langlands.Covering.KazhdanPatterson.KPJointLineGenerators

/-! # A spectral expansion of the genuine continuous covering period -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (1+1) 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (1+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ

open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open NormalizedTwoCocycle.Extension (inl)
open scoped _root_.InnerProductSpace _root_.Topology
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Q" => C.jointCoverContinuous hδ
local instance : CompleteSpace Q := (C.jointCoverContinuous_closed hδ).completeSpace_coe
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable {C hδ} {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
    {J : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ}
variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
namespace CoverPeriodModel
variable (A : C.CoverPeriodModel hδ β)
local notation "U" => A.unitary
local notation "τ" => A.volume
variable [IsFiniteMeasure δ] {V : Finset (FinitePlace K)}
    {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n}
local notation "Words" => List ({v // v ∉ V} × ℕ × ℤ)
local notation "W" => fun l : Words => C.jointTameOperator hδ hv (tameLetters l)
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain Unramified
open NumberField hiding FinitePlace InfinitePlace
open scoped ComplexConjugate Real
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "card" => fun w : {v // v ∉ V} => (LocalFieldData.ofInstances
  (HeightOneSpectrum.adicAbv K w.val).Completion).residueCardinality

omit [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)] in
/-- The operator for a concatenation uses multiplication in the given order. -/
theorem tame_append (l r : List ({v // v ∉ V} × Fin 3 × Bool)) :
    C.jointTameOperator hδ hv (l ++ r) = C.jointTameOperator hδ hv l * C.jointTameOperator hδ hv r := by
  simp only [jointTameOperator, kpDiscreteWordOperator, kpHeckeProduct, List.map_append, List.prod_append]

variable {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
local notation "λ₀" => (Measure.count.prod MeasureTheory.volume : Measure (I × ℝ))
local notation "L" => Lp ℂ 2 τ
local notation "Z" => Lp ℂ 2 λ₀

/-- Data on the continuous spectrum for the empty word, including the three
local actions on synthesis and a single diagonal truncation expansion. -/
structure ContinuousLineData (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (J : H →L[ℂ] H) (B : ℝ → Set Y) where
  param : I → ℝ → {w // w ∉ V} → Pair
  line : ∀ i w, UnitaryLine fun t => param i t w
  left : L →L[ℂ] Z
  right : L →L[ℂ] Z
  base : ∀ y, J ((Q).starProjection (U y)) = U (left.adjoint (right y))
  actions : TameLineSynthesis line card (C.jointTameOperator hδ hv)
    (((U).toContinuousLinearEquiv : L →L[ℂ] H) ∘L left.adjoint)
  u : X → Z
  w : X → Z
  row_left : HasLocalRow left u
  row_right : HasLocalRow right w
  sq_left : ∀ i, MemLp u 2 ((τ).restrict (C.periodProjection ⁻¹' B i))
  sq_right : ∀ i, MemLp w 2 ((τ).restrict (C.periodProjection ⁻¹' B i))
  density : X × I × ℝ → ℂ
  exterior : X × I × ℝ → ℂ
  measurable : ∀ i, AEStronglyMeasurable density (((τ).restrict (C.periodProjection ⁻¹' B i)).prod λ₀)
  product : ∀ i, ∀ᵐ x ∂(τ).restrict (C.periodProjection ⁻¹' B i), ∀ᵐ y ∂λ₀,
    density (x,y) = w x y * conj (u x y)
  integrable : Integrable exterior ((τ).prod λ₀)
  slope : I → ℝ → ℂ
  const : I → ℝ → ℂ
  c : I → ℝ → ℂ
  d : I → ℝ → ℂ
  pole_left : IsPoleNumerator c
  pole_right : IsPoleNumerator d
  eq_zero : ∀ i, c i 0 = d i 0
  fixed : ∀ i, c i 0 ≠ 0 → IsHeckePair V (param i 0)
  expansion : ∀ᶠ r : ℝ in atTop, ∀ᵐ t ∂MeasureTheory.volume, ∀ i,
    lineRowTruncation τ (C.periodProjection ⁻¹' B r) density exterior i t =
      2 * r * slope i t + const i t + π * pairedPole (c i) (d i) (r / π) t

variable {A} {B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (1+1)))}

/-- Construct the normalized factorization for the entire family of words. -/
def ContinuousLineData.scaled (F : A.ContinuousLineData (I := I) hv J B) :
    ScaledLineRows F.line (jointMomentScale V)
      (fun l => isometryConj (U).symm ((W) l * J * (Q).starProjection))
      (fun i => C.periodProjection ⁻¹' B i) F.density where
  A := F.left
  C := F.right
  u := F.u
  w := F.w
  left := F.row_left
  right := F.row_right
  left_sq := F.sq_left
  right_sq := F.sq_right
  measurable := F.measurable
  product := F.product
  factor l := by
    rw [mul_assoc]
    exact F.actions.factor (by rfl) tame_append U (A := F.left.adjoint) (C := F.right)
      (fun _ => rfl) F.base l

variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- The global constant `z` scales the entire correction. It may be zero. -/
theorem ContinuousLineData.spectralAsymptotic (F : A.ContinuousLineData (I := I) hv J B)
    (hβ : C.ProjectionMeasure (δ₀) β)
    (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    {k : Words → M → ℂ} {z : ℂ} {t : Words → ℂ}
    (hp : C.JointCoverPresentation hδ V hv β k z t)
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (k []))
    (h0 : ∀ v, J v = ∫ g, k [] g • R g v ∂β) :
    SpectralAsymptotic V t (fun i l => (jointMomentScale V l * z) * C.coveringPeriod (k l) (B i)) := by
  have : IsFiniteMeasure τ := A.finiteVolume hβ hm hb ho
  have : β.IsHaarMeasure := hβ.1
  have hτ : Tendsto (fun i => τ (C.periodProjection ⁻¹' (B i))ᶜ) atTop (𝓝 0) := by
    refine ho.congr' (Eventually.of_forall fun i => ?_)
    exact ((C.periodProjection_preserving hβ A.compatible).measure_preimage (hm i).compl.nullMeasurableSet).symm
  obtain ⟨cells⟩ := (inferInstance : Nonempty (PeriodCells X))
  apply A.spectralAsymptotic_of_continuous cells hβ hm hb ho hp hf h0
  have h := (F.scaled.spectralAsymptotic cells (jointMomentScale_ne_zero V) hτ F.integrable
    F.pole_left F.pole_right F.eq_zero F.fixed F.expansion).scale z
  simp only [Pi.zero_apply, mul_zero, ← mul_assoc, mul_comm z (jointMomentScale V _)] at h
  exact h

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
