import Langlands.Covering.KazhdanPatterson.KPJointCoverLines
import Langlands.Covering.KazhdanPatterson.KPJointPositiveCells

/-! # Discrete covering squares from a one-sided estimate on the full period -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis.OperatorIdeals

private theorem conj_square {L H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : H ≃ₗᵢ[ℂ] L) (T : H →L[ℂ] H) :
    isometryConj e (T * T.adjoint) = isometryConj e T * (isometryConj e T).adjoint := by
  have he : isometryConj e T.adjoint = (isometryConj e T).adjoint := by
    ext1 y
    obtain ⟨y,rfl⟩ := e.surjective y
    apply ext_inner_left ℂ
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [ContinuousLinearMap.adjoint_inner_right, isometryConj_apply, isometryConj_apply,
      e.inner_map_map, e.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
  rw [← he]
  exact isometryConj_comp e _ _

theorem HasPeriodRows.square_limit {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H} {T : H →L[ℂ] H} {k : X → H} (h : HasPeriodRows U T k)
    (b : PeriodCells X) : b.HasLimit (isometryConj U.symm (T * T.adjoint)) (fun x => inner ℂ (k x) (k x)) := by
  have hr : HasLocalRow (T.adjoint ∘L (U : Lp ℂ 2 μ →L[ℂ] H)) k := by
    refine ⟨h.1.locallyIntegrable, fun z => ?_⟩
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      LinearIsometryEquiv.adjoint_eq_symm]
    exact h.2 z
  filter_upwards [hr.tendsto b] with x hx
  apply (hx.inner hx).congr'
  refine Eventually.of_forall fun m => ?_
  change inner ℂ (T.adjoint (U _)) (T.adjoint (U _)) = inner ℂ _ (U.symm (T (T.adjoint (U _))))
  rw [T.adjoint_inner_left, ← U.inner_map_map (𝕜 := ℂ) (b.vector μ m x), U.apply_symm_apply]

end Langlands.KazhdanPatterson.RankTwoMoments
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
private local instance : CompleteSpace Q := (C.jointCoverContinuous_closed hδ).completeSpace_coe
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
variable {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
variable {A} {B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (1+1)))}
open scoped Real
open private comm_adjoint from Langlands.Covering.KazhdanPatterson.KPJointCoverPeriodSplit
local notation "P" => C.jointCoverBase hδ
private local instance : CompleteSpace P := (C.jointCoverBase_closed hδ).completeSpace_coe
private local instance : T2Space X := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
local notation "L" => Lp ℂ 2 τ
local notation "D₁" => fun i => C.periodProjection ⁻¹' B i
local notation "J₁" => isometryConj (U).symm (J * (Q).starProjection)

namespace ContinuousLineData
variable (F : A.ContinuousLineData (I := I) hv J B)

/-- Linear term to be subtracted from the full cutoff for the empty word. -/
def mainTerm (r : ℝ) : ℂ := (r : ℂ) * (2 * lineSum F.slope)

section
variable [IsFiniteMeasure A.volume]

theorem limit (b : PeriodCells X) :
    b.HasLimit J₁ (fun x => inner ℂ (F.u x) (F.w x)) := by
  filter_upwards [F.row_left.tendsto b,F.row_right.tendsto b] with x hu hw
  apply (hu.inner hw).congr'
  refine Eventually.of_forall fun m => ?_
  change inner ℂ _ _ = inner ℂ _ ((U).symm (J ((Q).starProjection (U (b.vector τ m x)))))
  rw [F.base, LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.adjoint_inner_right]

omit [IsFiniteMeasure A.volume] in
theorem integrable_pair (r : ℝ) :
    IntegrableOn (fun x => inner ℂ (F.u x) (F.w x)) ((D₁) r) τ := by
  refine (L2.integrable_inner (𝕜 := ℂ) ((F.sq_left r).toLp _) ((F.sq_right r).toLp _)).congr ?_
  filter_upwards [(F.sq_left r).coeFn_toLp,(F.sq_right r).coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem tendsto (b : PeriodCells X) (ho : Tendsto (fun i => τ ((D₁) i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun r => (∫ x in (D₁) r, b.diagonal J₁ x ∂τ) - F.mainTerm r) atTop
      (𝓝 (lineSum F.const + π * ∑' i, F.c i 0)) := by
  let G₁ := fun (r : ℝ) i t => 2 * r * F.slope i t + F.const i t +
    π * pairedPole (F.c i) (F.d i) (r / π) t
  have hG : DiagonalExpansion G₁ F.slope F.const F.c F.d := by
    refine ⟨F.eq_zero,?_⟩
    filter_upwards [F.expansion] with r hr₁
    exact ⟨(lineRowTruncation_integrable (F.scaled.integrable r) F.integrable).congr hr₁, fun _ _ _ => rfl⟩
  have h := lineRowTruncation_tendsto F.line ho F.scaled.integrable F.integrable []
  simp only [word, List.map_nil, List.prod_nil, one_mul] at h
  have h' := (hG.tendsto F.pole_left F.pole_right).sub h
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [F.expansion] with r hr₁
  have he := F.scaled.integral b r [] (jointMomentScale_ne_zero V [])
  have ht : C.jointTameOperator hδ hv (tameLetters []) = 1 := rfl
  simp only [ht, one_mul, show jointMomentScale V [] = 1 from rfl, word,
    List.map_nil, List.prod_nil] at he
  rw [he, lineSum_congr hr₁, mainTerm]
  unfold G₁
  ring

end
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- For a positive square, the predicted continuous linear term is enough
as an upper estimate for the geometric period up to a bounded error. -/
theorem discrete_square (hβ : C.ProjectionMeasure (δ₀) β)
    (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    (f g : C_c(M, ℂ)) {T : H →L[ℂ] H}
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε f)
    (hJ : ∀ v, J v = ∫ y, f y • R y v ∂β) (hT : ∀ v, T v = ∫ y, g y • R y v ∂β)
    (hsq : J = T * T.adjoint) {c : ℝ}
    (hub : ∀ᶠ r in atTop, (C.coveringPeriod f (B r) - F.mainTerm r).re ≤ c) :
    IsHilbertSchmidt (C.jointCoverDiscrete hδ T) ∧ IsTraceClass (C.jointCoverDiscrete hδ J) := by
  have : IsFiniteMeasure τ := A.finiteVolume hβ hm hb ho
  have : β.IsHaarMeasure := hβ.1
  have hτ : Tendsto (fun i => τ ((D₁) i)ᶜ) atTop (𝓝 0) := by
    refine ho.congr' (Eventually.of_forall fun i => ?_)
    exact ((C.periodProjection_preserving hβ A.compatible).measure_preimage (hm i).compl.nullMeasurableSet).symm
  have hk i : IsCompact ((D₁) i) := C.periodProjection_proper.isCompact_preimage (hb i)
  obtain ⟨b⟩ := (inferInstance : Nonempty (PeriodCells X))
  obtain ⟨k,hk'⟩ := (A.diagonal g hT).exists_periodRows
  let Δ₁ := fun x => inner ℂ (k x) (k x)
  have hi (i) : IntegrableOn Δ₁ ((D₁) i) τ :=
    (hk'.1.inner hk'.1).continuousOn.integrableOn_compact (hk i)
  have hg (r) : C.coveringPeriod f (B r) = ∫ x in (D₁) r, Δ₁ x ∂τ := by
    have hd : HasContinuousDiagonal ((1 : ℂ) • isometryConj (U).symm J) Δ₁ := by
      rw [one_smul,hsq]
      exact hk'.diagonal hk'
    simpa only [one_mul] using A.integral hβ f hJ 1 hd (hm r)
  let S := C.jointCoverDiscrete hδ T
  have hdisc : C.jointCoverDiscrete hδ J = S * S.adjoint := by
    have hc := comm_adjoint g hT
    change J * (P).starProjection = (T * (P).starProjection) * star (T * (P).starProjection)
    rw [star_mul, (isSelfAdjoint_starProjection P).star_eq, ← mul_assoc, mul_assoc T,
      (P).isIdempotentElem_starProjection.eq, hsq, mul_assoc, mul_assoc]
    exact congrArg (T * ·) hc.eq.symm
  have he : isometryConj (U).symm (T * T.adjoint) =
      isometryConj (U).symm S * (isometryConj (U).symm S).adjoint + J₁ := by
    rw [← conj_square, ← hdisc, ← hsq, ← jointCoverIntegral_continuous hf hJ]
    ext1 v
    change (U).symm (J (U v)) = (U).symm (J ((P).starProjection (U v))) +
      (U).symm (J (((P)ᗮ).starProjection (U v)))
    exact (congrArg (fun x : H => (U).symm (J x))
      ((P).starProjection_add_starProjection_orthogonal (U v)).symm).trans
      ((congrArg (U).symm (map_add J _ _)).trans (map_add (U).symm _ _))
  let a := (lineSum F.const + π * ∑' i, F.c i 0).re
  have hlo := (Complex.continuous_re.continuousAt.tendsto.comp (F.tendsto b hτ)).eventually
    (lt_mem_nhds (show a - 1 < a by linarith))
  have hlim := (hk'.square_limit b).sub (F.limit b) he
  have hs := hlim.isHilbertSchmidt (fun i => (hk i).measurableSet) hτ
    (fun i => (hi i).sub (F.integrable_pair i)) («M» := c - (a - 1)) (by
      filter_upwards [hub,hlo] with i hu hl
      rw [integral_sub (hi i) (F.integrable_pair i), ← hg i,
        ← integral_congr_ae (ae_restrict_of_ae (F.limit b).diagonal)]
      change a - 1 < ((∫ x in (D₁) i, b.diagonal J₁ x ∂τ) - F.mainTerm i).re at hl
      simp only [Complex.sub_re] at hu hl ⊢
      linarith)
  have hs' := isHilbertSchmidt_isometryConj (U).symm.symm _ hs
  rw [isometryConj_symm] at hs'
  rw [hdisc]
  exact ⟨hs', hilbertSchmidtProductTraceClass H H _ _ (isHilbertSchmidt_adjoint S hs') hs'⟩

end ContinuousLineData
end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
