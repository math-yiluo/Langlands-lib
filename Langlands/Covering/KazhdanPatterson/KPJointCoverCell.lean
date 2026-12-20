import Langlands.Covering.KazhdanPatterson.KPJointCellCutoff
import Langlands.Covering.KazhdanPatterson.KPJointCoverPresentation
import Langlands.Covering.KazhdanPatterson.KPJointCoverPeriodSplit

/-! # A covering cutoff expansion using only the complementary action -/
/-! # Continuous rows for a discrete quotient period -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.Analysis RankTwoMoments
open scoped CompactlySupported ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (LeftQuotient Γ))
    (hν : IsCompatible Γ μ Measure.count ν) (f : C_c(G, ℂ))
local notation "X" => LeftQuotient Γ
local notation "H" => Lp ℂ 2 ν
local notation "R" => quotientRightRegular Γ ν hν.right_invariant
open Langlands.Analysis.OperatorIdeals Filter
open scoped _root_.Topology

/-- Subtraction of a trace-class summand from a single quotient convolution. -/
theorem kpQuotientConvolution.cutoff [IsFiniteMeasure ν] (b : PeriodCells X)
    {S Q : H →L[ℂ] H} (hs : IsTraceClass S) (he : kpQuotientConvolution Γ μ ν hν f = S + Q)
    {D : ℝ → Set X} (hm : ∀ i, MeasurableSet (D i)) (hk : ∀ i, IsCompact (D i))
    (ho : Tendsto (fun i => ν (D i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => (∫ x in D i, twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h) f x ∂ν) -
      ∫ x in D i, b.diagonal Q x ∂ν) atTop (𝓝 (operatorTrace S)) := by
  have := hν.regular
  have := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  have := leftQuotient_locallyCompactSpace Γ
  let θ : G ≃ₜ* G := ContinuousMulEquiv.refl G
  have hθΓ (x : G) : θ x ∈ Γ ↔ x ∈ Γ := Iff.rfl
  have hθid : (⇑(quotientAutomorphism Γ θ hθΓ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hθν : MeasurePreserving (quotientAutomorphism Γ θ hθΓ).symm ν ν := by
    rw [hθid]
    exact MeasurePreserving.id _
  have htwist : twistOperator Γ θ hθΓ ν hθν = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
    refine ContinuousLinearMap.ext fun v => Lp.ext
      ((twistOperator_coeFn Γ θ hθΓ ν hθν v).trans (Filter.Eventually.of_forall fun q => ?_))
    rw [hθid]
    rfl
  let ker := twistedQuotientKernel Γ θ (fun g h => (hθΓ g).2 h) (f : G → ℂ)
  have hop : ∀ v : H, ⇑(kpQuotientConvolution Γ μ ν hν f v) =ᵐ[ν] fun x => ∫ y, ker x y * v y ∂ν := by
    intro v
    have h := twistedKernelOperator_ae_eq μ Γ ν hν θ hθΓ hθν R
      (norm_quotientRightRegular_apply Γ ν hν.right_invariant)
      (aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ)
      (quotientRightRegular_coeFn Γ ν hν.right_invariant) f v
    rw [htwist, ContinuousLinearMap.comp_id] at h
    exact h
  have hc : Continuous (Function.uncurry ker) :=
    continuous_uncurry_twistedQuotientKernel Γ θ θ.continuous _ f
  have hi : ∀ x, Integrable (ker x) ν := fun x =>
    (memLp_twistedQuotientKernel_row Γ ν θ hθΓ f x 1).integrable (by rfl)
  have hd : ∀ x, ker x x = twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h) f x := by
    intro x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep x
    rfl
  simpa only [hd] using b.cutoff hop hc hi hs he hm hk ho

end Langlands.KazhdanPatterson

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
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ


variable {C hδ}

namespace CoverPeriodModel
variable {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
    (A : C.CoverPeriodModel hδ β)
local notation "U" => A.unitary
local notation "τ" => A.volume
open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open scoped _root_.InnerProductSpace _root_.Topology
local notation "P" => C.jointCoverBase hδ
private local instance : CompleteSpace P := (C.jointCoverBase_closed hδ).completeSpace_coe
private local instance : T2Space X := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]


/-- Finite volume follows already from the compact cutoffs and omitted mass. -/
theorem finiteVolume (hβ : C.ProjectionMeasure (δ₀) β)
    {B : ℝ → Set Y} (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0)) : IsFiniteMeasure τ := by
  obtain ⟨i,hi⟩ := (ho.eventually (gt_mem_nhds (show (0 : ENNReal) < ⊤ from ENNReal.zero_lt_top))).exists
  have h := C.periodProjection_preserving hβ A.compatible
  have hc : τ (C.periodProjection ⁻¹' (B i))ᶜ < ⊤ := by
    rw [← Set.preimage_compl, h.measure_preimage (hm i).compl.nullMeasurableSet]
    exact hi
  have := A.compatible.regular
  have hB := C.periodProjection_proper.isCompact_preimage (hb i)
  constructor
  rw [← measure_add_measure_compl hB.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨hB.measure_lt_top,hc⟩

variable [IsFiniteMeasure A.volume] (b : PeriodCells (LeftQuotient
    (kpSplitCentreRationalSubgroup C.datum C.rationalLift)))

/-- Integral of the diagonal on the orthogonal complement of the genuine discrete
spectrum, evaluated on a cutoff pulled back from the ordinary quotient. -/
def cellRemainder (J : H →L[ℂ] H) (D₀ : Set Y) : ℂ :=
  ∫ x in C.periodProjection ⁻¹' D₀,
    b.diagonal (isometryConj (U).symm (J * ((P)ᗮ).starProjection)) x ∂τ

theorem cellRemainder_tendsto (hβ : C.ProjectionMeasure (δ₀) β)
    {B : ℝ → Set Y} (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    {J : H →L[ℂ] H} (f : C_c(M, ℂ)) (hJ : ∀ v, J v = ∫ g, f g • R g v ∂β)
    (hc : IsTraceClass (C.jointCoverDiscrete hδ J)) :
    Tendsto (fun i => C.coveringPeriod f (B i) - A.cellRemainder b J (B i)) atTop
      (𝓝 (operatorTrace (C.jointCoverDiscrete hδ J))) := by
  have : β.IsHaarMeasure := hβ.1
  have hτ : Tendsto (fun i => τ (C.periodProjection ⁻¹' (B i))ᶜ) atTop (𝓝 0) := by
    refine ho.congr' (Eventually.of_forall fun i => ?_)
    exact ((C.periodProjection_preserving hβ A.compatible).measure_preimage (hm i).compl.nullMeasurableSet).symm
  have he : kpQuotientConvolution Γ β τ A.compatible f =
      isometryConj (U).symm (C.jointCoverDiscrete hδ J) +
      isometryConj (U).symm (J * ((P)ᗮ).starProjection) := by
    rw [← A.convolution f hJ]
    ext1 v
    change (U).symm (J (U v)) = (U).symm (J ((P).starProjection (U v))) +
      (U).symm (J (((P)ᗮ).starProjection (U v)))
    exact (congrArg (fun x : H => (U).symm (J x))
      ((P).starProjection_add_starProjection_orthogonal (U v)).symm).trans
      ((congrArg (U).symm (map_add J _ _)).trans (map_add (U).symm _ _))
  have ht := kpQuotientConvolution.cutoff Γ β τ A.compatible f b
    (isTraceClass_isometryConj (U).symm _ hc) he
    (fun i => (C.periodProjection_proper.isCompact_preimage (hb i)).measurableSet)
    (fun i => C.periodProjection_proper.isCompact_preimage (hb i)) hτ
  rw [operatorTrace_isometryConj _ _ hc] at ht
  simp_rw [fun i => C.coveringPeriod_eq_preimage hβ A.compatible f (hm i)]
  exact ht

variable [IsFiniteMeasure δ] {V : Finset (FinitePlace K)}
    {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n}
local notation "Words" => List ({v // v ∉ V} × ℕ × ℤ)
local notation "W" => fun l : Words => C.jointTameOperator hδ hv (tameLetters l)

/-- A joint presentation requires an expansion only for the cell integrals of
the word operators on the complement. The base is specified by the empty word. -/
theorem spectralAsymptotic_of_cells (hβ : C.ProjectionMeasure (δ₀) β)
    {B : ℝ → Set Y} (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    {k : Words → M → ℂ} {z : ℂ} {t : Words → ℂ}
    (hp : C.JointCoverPresentation hδ V hv β k z t)
    {J : H →L[ℂ] H} (h0 : ∀ v, J v = ∫ g, k [] g • R g v ∂β)
    (he : SpectralAsymptotic V 0 (fun i l => (jointMomentScale V l * z) *
      A.cellRemainder b ((W) l * J) (B i))) :
    SpectralAsymptotic V t (fun i l => (jointMomentScale V l * z) * C.coveringPeriod (k l) (B i)) := by
  obtain ⟨J₀,hJ,hk⟩ := hp
  have hbase : J₀ = J := by
    have h := (hk []).2.2.1
    change ∀ v, ((W) [] * J₀) v = _ at h
    rw [show (W) [] = 1 from rfl, one_mul] at h
    ext1 v
    exact (h v).trans (h0 v).symm
  subst J₀
  obtain ⟨c,hc,he⟩ := he
  refine ⟨c,hc,fun l => ?_⟩
  obtain ⟨a,ha⟩ := he l
  simp only [Pi.zero_apply, zero_add] at ha
  let f : C_c(M, ℂ) := ⟨⟨k l, (hk l).1⟩, (hk l).2.1⟩
  have hd := A.cellRemainder_tendsto b hβ hm hb ho f (hk l).2.2.1
    (C.jointCoverDiscrete_traceClass hδ hJ ((W) l))
  rw [(hk l).2.2.2]
  refine ⟨a, ((hd.const_mul (jointMomentScale V l * z)).add ha).congr' (Eventually.of_forall fun i => ?_)⟩
  dsimp [f]
  ring

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
