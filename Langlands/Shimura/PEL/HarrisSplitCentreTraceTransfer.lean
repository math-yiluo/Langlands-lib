import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Shimura.PEL.HarrisDiscreteSeriesTraceIsolationReduction
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.PartitionOfUnity
import Langlands.Shimura.PEL.HarrisSplitCentreCutoff

/-! # Trace transfer along the positive split centre of the Harris group

The scalar average converts full-group trace realization into realization on the norm-one
section. It uses the character by which the positive scalars act and the product Haar measure
under the split-centre decomposition. The section realization then supplies the input to the
Harris trace isolation reduction. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.Analysis.OperatorIdeals
open Langlands.FiniteVectors
open scoped ContDiff InnerProductSpace Langlands.Shimura.KottwitzLocal TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

local notation "S" => ↥positiveRealScalars

private theorem isOpenEmbedding_positiveRealScalars :
    Topology.IsOpenEmbedding (fun r : S => (r.val : ℝ)) := by
  refine ⟨(Units.isEmbedding_val₀ (G₀ := ℝ)).comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have hrange : range (fun r : S => (r.val : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact r.property
    · intro hx
      exact ⟨⟨Units.mk0 x (ne_of_gt hx), hx⟩, rfl⟩
  rw [hrange]
  exact isOpen_Ioi

section SplitCentre

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G" => σ.Points ℝ
local notation "G₁" => ↥(normOne σ)

/-- Integrate a weighted function along the positive scalar fibres of the norm-one group. -/
def splitCentreAverage (α : Measure S) (w : S → ℂ) (f : G → ℂ) (g : G₁) : ℂ :=
  ∫ r : S, w r * f (scalarPoint σ r.val * g.val) ∂α

/-- Push forward product measure by the split-centre decomposition. -/
def splitCentreProductMeasure (α : Measure S) (μ : Measure G₁) : Measure G :=
  (α.prod μ).map (splitCentreEquiv σ)

variable [Module.Finite ℚ A]

/-- For Haar measures on the two factors, the split-centre product measure is Haar. -/
theorem isHaarMeasure_splitCentreProductMeasure
    (α : Measure S) (μ : Measure G₁) [IsHaarMeasure α] [IsHaarMeasure μ]
    [SFinite α] [SFinite μ] :
    IsHaarMeasure (splitCentreProductMeasure σ α μ) := by
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  exact (splitCentreContinuousEquiv σ).isHaarMeasure_map _

private theorem hasCompactSupport_scalarFibre {f : G → ℂ} (hf : HasCompactSupport f)
    (g : G₁) : HasCompactSupport fun r : S => f (scalarPoint σ r.val * g.val) := by
  let e := (splitCentreContinuousEquiv σ).toHomeomorph
  have hK := (hf.comp_homeomorph e).image (f := Prod.fst) continuous_fst
  refine HasCompactSupport.intro hK (fun r hr => ?_)
  by_contra h
  exact hr ⟨(r, g), subset_tsupport (f ∘ e) h, rfl⟩

private theorem integrable_scalarFibre {f : G → ℂ}
    (hcont : Continuous f) (hcompact : HasCompactSupport f)
    (α : Measure S) [IsFiniteMeasureOnCompacts α] {w : S → ℂ} (hw : Continuous w)
    (g : G₁) :
    Integrable (fun r : S => w r * f (scalarPoint σ r.val * g.val)) α := by
  let e := splitCentreContinuousEquiv σ
  have h : Continuous fun r : S => f (e (r, g)) :=
    hcont.comp (e.continuous.comp (continuous_id.prodMk continuous_const))
  exact (hw.mul h).integrable_of_hasCompactSupport
    (hasCompactSupport_scalarFibre σ hcompact g).mul_left

/-- The section average is supported in the projection of the compact group support. -/
theorem hasCompactSupport_splitCentreAverage {f : G → ℂ} (hf : HasCompactSupport f)
    (α : Measure S) (w : S → ℂ) : HasCompactSupport (splitCentreAverage σ α w f) := by
  let : T2Space G₁ := t2Space_normOne σ
  let e := (splitCentreContinuousEquiv σ).toHomeomorph
  have hK := (hf.comp_homeomorph e).image (f := Prod.snd) continuous_snd
  refine HasCompactSupport.intro hK (fun g hg => ?_)
  unfold splitCentreAverage
  have hzero (r : S) : f (scalarPoint σ r.val * g.val) = 0 := by
    by_contra h
    exact hg ⟨(r, g), subset_tsupport (f ∘ e) h, rfl⟩
  exact integral_eq_zero_of_ae (.of_forall fun r => mul_eq_zero_of_right (w r) (hzero r))

private theorem isSmoothReal_setIntegral_scalarMul
    (α : Measure S) [IsFiniteMeasureOnCompacts α] {K : Set S} (hK : IsCompact K)
    {w : S → ℂ} (hw : Continuous w) {f : G → ℂ} (hf : σ.IsSmoothReal f) :
    σ.IsSmoothReal (fun g => ∫ r in K, w r * f (scalarPoint σ r.val * g) ∂α) := by
  intro d c g₀
  let R : S → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun r =>
    (r.val : ℝ) • ContinuousLinearMap.id ℝ _
  have hR : Continuous R :=
    (Units.continuous_val.comp continuous_subtype_val).smul continuous_const
  have hRcoord (r : S) (g : G) :
      R r (c g.realElement) = c (scalarPoint σ r.val * g).realElement := by
    rw [AlgebraInvolution.Points.realElement_mul]
    change (r.val : ℝ) • c g.realElement =
      c (algebraMap ℝ (ℝ ⊗[ℚ] A) (r.val : ℝ) * g.realElement)
    rw [← Algebra.smul_def, map_smul]
  choose Ω F hΩ hmem hF hfF using fun r : S => hf d c (scalarPoint σ r.val * g₀)
  have hjoint : Continuous fun p : S × (Fin d → ℝ) => R p.1 p.2 :=
    (hR.comp continuous_fst).clm_apply continuous_snd
  have htube (r : S) : ∃ U : Set S, ∃ V : Set (Fin d → ℝ), IsOpen U ∧ IsOpen V ∧ r ∈ U ∧
      c g₀.realElement ∈ V ∧ U ×ˢ V ⊆ (fun p : S × (Fin d → ℝ) => R p.1 p.2) ⁻¹' Ω r := by
    refine isOpen_prod_iff.mp ((hΩ r).preimage hjoint) r (c g₀.realElement) ?_
    change R r (c g₀.realElement) ∈ Ω r
    rw [hRcoord]
    exact hmem r
  choose U V hU hV hrU hgV hUV using htube
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU (fun r _ => mem_iUnion.mpr ⟨r, hrU r⟩)
  have hcover : K ⊆ ⋃ i : t, U i := by
    intro r hr
    obtain ⟨i, hi, hri⟩ : ∃ i ∈ t, r ∈ U i := by simpa using ht hr
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hri⟩
  let e := isOpenEmbedding_positiveRealScalars
  let : SecondCountableTopology S := e.secondCountableTopology
  let : LocallyCompactSpace S := e.locallyCompactSpace
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate hK.isClosed
    (fun i : t => U i) (fun i => hU i) hcover
  let V₀ : Set (Fin d → ℝ) := ⋂ i ∈ t, V i
  have hV₀ : IsOpen V₀ := isOpen_biInter_finset fun i _ => hV i
  have hgV₀ : c g₀.realElement ∈ V₀ := mem_iInter₂.mpr fun i _ => hgV i
  let K' (i : t) : Set S := K ∩ tsupport (ψ i)
  have hK' (i : t) : IsCompact (K' i) := hK.inter_right (isClosed_tsupport _)
  have hgood (i : t) (r : S) (hr : r ∈ K' i) (y : Fin d → ℝ) (hy : y ∈ V₀) :
      R r y ∈ Ω i := by
    have hp : (r, y) ∈ U i ×ˢ V i := ⟨hψ i hr.2, biInter_subset_of_mem i.2 hy⟩
    exact hUV i hp
  let weight (i : t) (r : S) : ℂ := ((ψ i r : ℝ) : ℂ) * w r
  have hweight (i : t) : Continuous (weight i) :=
    (Complex.continuous_ofReal.comp (ψ i).continuous).mul hw
  refine ⟨V₀, fun y => ∑ i : t, ∫ r in K' i, weight i r * F i (R r y) ∂α,
    hV₀, hgV₀, ContDiffOn.sum fun i _ => ?_, ?_⟩
  · exact (Langlands.Analysis.compactLinearParameterIntegral S (Fin d → ℝ) (Fin d → ℝ) α
      (K' i) (hK' i) V₀ hV₀ (Ω i) (hΩ i) (weight i) (hweight i) R hR (F i) (hF i) (hgood i)).1
  · intro g hg
    have hsum (r : S) (hr : r ∈ K) : ∑ i : t, weight i r = w r := by
      have h := ψ.sum_eq_one hr
      rw [finsum_eq_sum_of_fintype] at h
      simp only [weight, ← Finset.sum_mul, ← Complex.ofReal_sum, h, Complex.ofReal_one, one_mul]
    have hfg : Continuous fun r : S => f (scalarPoint σ r.val * g) :=
      (continuous_of_isSmoothReal σ hf).comp
        (((continuous_scalarPoint σ).comp continuous_subtype_val).mul continuous_const)
    have hint (i : t) : IntegrableOn (fun r : S => weight i r * f (scalarPoint σ r.val * g)) K α :=
      ((hweight i).mul hfg).continuousOn.integrableOn_compact hK
    calc
      _ = ∫ r in K, ∑ i : t, weight i r * f (scalarPoint σ r.val * g) ∂α := by
        refine setIntegral_congr_fun hK.measurableSet fun r hr => ?_
        rw [← Finset.sum_mul, hsum r hr]
      _ = ∑ i : t, ∫ r in K, weight i r * f (scalarPoint σ r.val * g) ∂α :=
        integral_finsetSum _ fun i _ => hint i
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport (ψ i))
          (fun r hr => by simp [weight, image_eq_zero_of_notMem_tsupport hr]),
          Measure.restrict_restrict (isClosed_tsupport _).measurableSet, Set.inter_comm]
        refine setIntegral_congr_fun (hK' i).measurableSet fun r hr => ?_
        rw [hRcoord, ← hfF i _ (hRcoord r g ▸ hgood i r hr _ hg)]

/-- Averaging a smooth, compactly supported function yields a smooth section function. -/
theorem isSmoothOnNormOne_splitCentreAverage
    (α : Measure S) [IsFiniteMeasureOnCompacts α] {w : S → ℂ} (hw : Continuous w) {f : G → ℂ}
    (hf : σ.IsSmoothReal f) (hcompact : HasCompactSupport f) :
    IsSmoothOnNormOne σ (splitCentreAverage σ α w f) := by
  let e := (splitCentreContinuousEquiv σ).toHomeomorph
  let K := Prod.fst '' tsupport (f ∘ e)
  have hK : IsCompact K := (hcompact.comp_homeomorph e).image continuous_fst
  have hsection (g : G₁) :
      (∫ r in K, w r * f (scalarPoint σ r.val * g.val) ∂α) = splitCentreAverage σ α w f g := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
    have hzero : f (scalarPoint σ r.val * g.val) = 0 := by
      by_contra hn
      exact hr ⟨(r, g), subset_tsupport (f ∘ e) hn, rfl⟩
    rw [hzero, mul_zero]
  intro d c g₀
  obtain ⟨Ω, F, hΩ, hmem, hF, hfF⟩ := isSmoothReal_setIntegral_scalarMul σ α hK hw hf d c g₀.val
  exact ⟨Ω, F, hΩ, hmem, hF, fun g hg => (hsection g).symm.trans (hfF g.val hg)⟩

end SplitCentre

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K₀" => harrisCompactFactor D C

/-- Scalar averaging preserves finiteness under left translation by the Harris compact factor. -/
theorem isFiniteVector_splitCentreAverage
    (α : Measure S) [IsFiniteMeasureOnCompacts α] {w : S → ℂ} (hw : Continuous w)
    {f : G → ℂ} (hcont : Continuous f) (hcompact : HasCompactSupport f)
    (hfinite : IsFiniteVector (Langlands.FunctionAction.functionRepresentation K₀ G) f) :
    IsFiniteVector (normOneLeftTranslation D C) (splitCentreAverage σ α w f) := by
  let : Module.Finite ℚ A := D.finite_rat
  let ρ := Langlands.FunctionAction.functionRepresentation K₀ G
  let V := orbitSpan ρ f
  let : Module.Finite ℂ V := hfinite
  have hint (v : G → ℂ) (hv : v ∈ V) (g : G₁) :
      Integrable (fun r : S => w r * v (scalarPoint σ r.val * g.val)) α := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact integrable_scalarFibre σ (hcont.comp (continuous_const.mul continuous_id))
        (hcompact.comp_homeomorph (Homeomorph.mulLeft k.val⁻¹)) α hw g
    | zero => simp
    | add v u _ _ hv hu =>
      exact (hv.add hu).congr (.of_forall fun _ => (mul_add _ _ _).symm)
    | smul a v _ hv =>
      exact (hv.smul a).congr (.of_forall fun _ => (mul_smul_comm a _ _).symm)
  let average : V →ₗ[ℂ] (G₁ → ℂ) :=
    { toFun := fun v => splitCentreAverage σ α w v.val
      map_add' := fun v u => by
        funext g
        simp only [splitCentreAverage, Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (hint v.val v.property g) (hint u.val u.property g)
      map_smul' := fun a v => by
        funext g
        simp only [splitCentreAverage, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply,
          mul_smul_comm, integral_smul] }
  apply Submodule.finiteDimensional_of_le (S₂ := average.range)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨ρ k f, action_mem_orbitSpan ρ k f⟩, ?_⟩
  funext g
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hcomm : k.val⁻¹ * scalarPoint σ r.val = scalarPoint σ r.val * k.val⁻¹ :=
    Subgroup.mem_center_iff.mp (scalarCentral σ r.val).property k.val⁻¹
  change w r * f (k.val⁻¹ * (scalarPoint σ r.val * g.val)) =
    w r * f (scalarPoint σ r.val * (k.val⁻¹ * g.val))
  rw [← mul_assoc, hcomm, mul_assoc]

/-- The integrated action of the section average with the split central character
as weight equals the integrated action on the full group. -/
theorem integral_splitCentreAverage_smul_action
    (α : Measure S) (μ : Measure G₁) [IsFiniteMeasureOnCompacts α]
    [IsFiniteMeasureOnCompacts μ] [SFinite α] [SFinite μ]
    {f : G → ℂ} (hcont : Continuous f) (hcompact : HasCompactSupport f)
    (P : RealRepresentation.{u,v,w,h} D C) {weight : S → ℂ}
    (hscalar : ∀ (r : S) (x : P.Space), P.action (scalarPoint σ r.val) x = weight r • x)
    (x : P.Space) :
    Integrable (fun g : G₁ => splitCentreAverage σ α weight f g • P.action g.val x) μ ∧
      Integrable (fun g : G => f g • P.action g x) (splitCentreProductMeasure σ α μ) ∧
      ∫ g : G₁, splitCentreAverage σ α weight f g • P.action g.val x ∂μ =
        ∫ g : G, f g • P.action g x ∂(splitCentreProductMeasure σ α μ) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let e := (splitCentreContinuousEquiv σ).toHomeomorph
  let integrand (p : S × G₁) : P.Space := f (e p) • P.action (e p) x
  have hcontinuous : Continuous integrand :=
    (hcont.comp e.continuous).smul (P.continuous_action.comp (e.continuous.prodMk continuous_const))
  have hint : Integrable integrand (α.prod μ) :=
    hcontinuous.integrable_of_hasCompactSupport (hcompact.comp_homeomorph e).smul_right
  have hinner (g : G₁) : (∫ r : S, integrand (r, g) ∂α) =
      splitCentreAverage σ α weight f g • P.action g.val x := by
    calc
      _ = ∫ r : S, (weight r * f (e (r, g))) • P.action g.val x ∂α := by
        refine integral_congr_ae (.of_forall fun r => ?_)
        change f (e (r, g)) • P.action (scalarPoint σ r.val * g.val) x = _
        rw [map_mul]
        change f (e (r, g)) • P.action (scalarPoint σ r.val) (P.action g.val x) = _
        rw [hscalar, smul_smul, mul_comm]
      _ = _ := integral_smul_const (μ := α) (fun r : S => weight r * f (e (r, g))) (P.action g.val x)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hinner] using hint.integral_prod_right
  · exact (integrable_map_equiv e.toMeasurableEquiv _).2 hint
  · calc
      _ = ∫ g : G₁, ∫ r : S, integrand (r, g) ∂α ∂μ := by simp only [hinner]
      _ = ∫ p : S × G₁, integrand p ∂(α.prod μ) := (integral_prod_symm _ hint).symm
      _ = _ := (integral_map_equiv (μ := α.prod μ) e.toMeasurableEquiv
        (fun g : G => f g • P.action g x)).symm

/-- The full-group integrated operator tests the existing section trace predicate after averaging. -/
theorem hasTrace_splitCentreAverage_iff
    (α : Measure S) (μ : Measure G₁) [IsFiniteMeasureOnCompacts α]
    [IsFiniteMeasureOnCompacts μ] [SFinite α] [SFinite μ]
    {f : G → ℂ} (hcont : Continuous f) (hcompact : HasCompactSupport f)
    (P : RealRepresentation.{u,v,w,h} D C) {weight : S → ℂ}
    (hscalar : ∀ (r : S) (x : P.Space), P.action (scalarPoint σ r.val) x = weight r • x)
    (c : ℂ) :
    P.HasTrace μ (splitCentreAverage σ α weight f ∘ normalized σ) c ↔
      ∃ T : P.Space →L[ℂ] P.Space, IsTraceClass T ∧ operatorTrace T = c ∧
        ∀ x : P.Space, T x = ∫ g : G, f g • P.action g x ∂(splitCentreProductMeasure σ α μ) := by
  have hnorm (g : G₁) : normalized σ g.val = g := by
    simpa using normalized_scalarPoint_mul_normOne σ (1 : S) g
  have hchange (x : P.Space) :=
    integral_splitCentreAverage_smul_action D C α μ hcont hcompact P hscalar x
  unfold RealRepresentation.HasTrace
  simp_rw [Function.comp_apply, hnorm]
  constructor
  · rintro ⟨T, hT, hc, h⟩
    exact ⟨T, hT, hc, fun x => (h x).2.trans (hchange x).2.2⟩
  · rintro ⟨T, hT, hc, h⟩
    exact ⟨T, hT, hc, fun x => ⟨(hchange x).1, (h x).trans (hchange x).2.2.symm⟩⟩

private theorem continuous_splitScalarAction
    (P : RealRepresentation.{u,v,w,h} D C) {weight : S → ℂ}
    (hscalar : ∀ (r : S) (x : P.Space), P.action (scalarPoint σ r.val) x = weight r • x) :
    Continuous weight := by
  let : Nontrivial P.Space := P.irreducible.1
  obtain ⟨v, hv⟩ := exists_ne (0 : P.Space)
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hcont : Continuous fun r : S => P.action (scalarPoint σ r.val) v :=
    P.continuous_action.comp
      (((continuous_scalarPoint σ).comp continuous_subtype_val).prodMk continuous_const)
  exact (((continuous_const (y := v)).inner hcont).div_const ⟪v, v⟫_ℂ).congr
    fun r => by rw [hscalar, inner_smul_right, mul_div_cancel_right₀ _ hvv]

/-- Every smooth, compactly supported full-group test function with finite compact-factor span
gives a section function with the same traces at a specified inverse central character. -/
def HarrisSplitCentreTraceTransferStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (α : Measure S) (μ : Measure G₁),
    IsHaarMeasure α → IsHaarMeasure μ →
    ∀ P₀ : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ∀ f : G → ℂ, AlgebraInvolution.IsSmoothReal σ f → HasCompactSupport f →
      IsFiniteVector (Langlands.FunctionAction.functionRepresentation K₀ G) f →
      ∃ s : G₁ → ℂ, IsSmoothOnNormOne σ s ∧ HasCompactSupport s ∧
        IsFiniteVector (normOneLeftTranslation D C) s ∧
        ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
          ∀ c : ℂ, P.HasTrace μ (s ∘ normalized σ) c ↔
            ∃ T : P.Space →L[ℂ] P.Space, IsTraceClass T ∧ operatorTrace T = c ∧
              ∀ x : P.Space, T x = ∫ g : G, f g • P.action g x ∂(splitCentreProductMeasure σ α μ)

theorem harrisSplitCentreTraceTransfer : HarrisSplitCentreTraceTransferStatement.{u,v,w,h} D C := by
  intro χ α μ hα hμ P₀ hχ₀ f hsmooth hcompact hfinite
  let : IsHaarMeasure α := hα
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology S := isOpenEmbedding_positiveRealScalars.secondCountableTopology
  let : LocallyCompactSpace S := isOpenEmbedding_positiveRealScalars.locallyCompactSpace
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let weight (r : S) : ℂ := (χ⁻¹ (scalarCentral σ r.val) : ℂ)
  have hscalar (P : RealRepresentation.{u,v,w,h} D C)
      (hχ : HasCentralCharacter σ P.linearAction χ⁻¹) (r : S) (x : P.Space) :
      P.action (scalarPoint σ r.val) x = weight r • x :=
    hχ (scalarCentral σ r.val) x
  have hw : Continuous weight := continuous_splitScalarAction D C P₀ (hscalar P₀ hχ₀)
  have hcont : Continuous f := continuous_of_isSmoothReal σ hsmooth
  refine ⟨splitCentreAverage σ α weight f, isSmoothOnNormOne_splitCentreAverage σ α hw hsmooth hcompact,
    hasCompactSupport_splitCentreAverage σ hcompact α weight,
    isFiniteVector_splitCentreAverage D C α hw hcont hcompact hfinite, ?_⟩
  intro P hχ c
  exact hasTrace_splitCentreAverage_iff D C α μ hcont hcompact P (hscalar P hχ) c

/-- Realization of the fixed-character profile by a full-group integrated action. -/
def HarrisFullGroupTraceRealizationStatement
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁} (α : Measure S)
    (families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ)) : Prop :=
  ∀ profile : RealRepresentation.{u,v,w,h} D C → ℂ,
    (∀ P Q, P.IsEquivalent Q → profile P = profile Q) →
    (∃ (m : ℕ) (support : Fin m → RealRepresentation.{u,v,w,h} D C),
      ∀ P, HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        profile P ≠ 0 → ∃ j, P.IsEquivalent (support j)) →
    (∀ B ∈ families, ∀ t : Fin B.dim → ℝ, ∑ k, profile (B.constituent t k) = 0) →
    ∃ f : G → ℂ, AlgebraInvolution.IsSmoothReal σ f ∧ HasCompactSupport f ∧
      IsFiniteVector (Langlands.FunctionAction.functionRepresentation K₀ G) f ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        ∃ T : P.Space →L[ℂ] P.Space, IsTraceClass T ∧ operatorTrace T = profile P ∧
          ∀ x : P.Space, T x = ∫ g : G, f g • P.action g x ∂(splitCentreProductMeasure σ α μ)

/-- A Haar measure on the positive scalars and one system of families supply both
full-group trace realization and proper-induction disjointness at each character. -/
def HarrisFullGroupTraceIsolationSpectralInputs : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
    ∃ (α : Measure S) (families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ)), IsHaarMeasure α ∧
      HarrisFullGroupTraceRealizationStatement D C α families ∧
      HarrisProperInductionDisjointnessStatement D C families

/-- Full-group trace realization and proper-induction disjointness imply Harris trace isolation. -/
def HarrisFullGroupTraceIsolationReductionStatement : Prop :=
  HarrisFullGroupTraceIsolationSpectralInputs.{u,v,w,h} D C →
    HarrisDiscreteSeriesTraceIsolationStatement.{u,v,w,h} D C

theorem harrisFullGroupTraceIsolationReduction :
    HarrisFullGroupTraceIsolationReductionStatement.{u,v,w,h} D C := by
  classical
  intro hspectral
  refine harrisDiscreteSeriesTraceIsolationReduction D C ?_
  intro χ μ hμ
  obtain ⟨α, families, hα, hrealize, hdisjoint⟩ := hspectral χ μ hμ
  refine ⟨families, ?_, hdisjoint⟩
  intro profile hprofile hsupport hsum
  by_cases h : ∃ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹
  · obtain ⟨P₀, hχ₀⟩ := h
    obtain ⟨f, hsmooth, hcompact, hfinite, htrace⟩ := hrealize profile hprofile hsupport hsum
    obtain ⟨s, hsmooth', hcompact', hfinite', htransfer⟩ :=
      harrisSplitCentreTraceTransfer D C χ α μ hα hμ P₀ hχ₀ f hsmooth hcompact hfinite
    exact ⟨s, hsmooth', hcompact', hfinite', fun P hχ htemp =>
      (htransfer P hχ (profile P)).2 (htrace P hχ htemp)⟩
  · refine ⟨0, ?_, HasCompactSupport.zero, isFiniteVector_zero _, fun P hχ _ => (h ⟨P, hχ⟩).elim⟩
    intro d c g₀
    exact ⟨univ, fun _ => 0, isOpen_univ, mem_univ _, contDiffOn_const, fun _ _ => rfl⟩

end Langlands.Shimura.KottwitzReal
