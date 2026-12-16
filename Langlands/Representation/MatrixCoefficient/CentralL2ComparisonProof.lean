import Langlands.Representation.MatrixCoefficient.CentralL2ComparisonStatement
import Langlands.Representation.MatrixCoefficient.CentralL2SmoothVectorsProof
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The locally constant central L² space in the smooth model's completion -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Langlands.Renard.CompactRepresentation

open Induction

universe u

namespace CentralL2Comparison

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : Subgroup.center G →* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
  (μ : Measure (G ⧸ Subgroup.center G))

local notation "Q" => G ⧸ Subgroup.center G
local notation "A" => CentralLocallyConstantL2 χ hχ μ
local notation "N" => centralCovariantNorm χ hχ
local notation "ι" => centralL2ToLocallyConstant χ hχ μ
local notation "b₀" => centralL2Form χ hχ μ
local notation "ρ" => centralLocallyConstantL2Representation χ hχ μ

omit [IsTopologicalGroup G] in
theorem ae_eq_iff [μ.IsOpenPosMeasure] (f h : A) :
    N (f.val - h.val) =ᵐ[μ] 0 ↔ f = h := by
  constructor
  · intro he
    have hc := centralCovariantNorm_isLocallyConstant χ hχ (f - h : A).val (f - h : A).property.1
    have hz := Measure.eq_of_ae_eq he hc.continuous continuous_const
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact sub_eq_zero.mp (norm_eq_zero.mp (congrFun hz (QuotientGroup.mk x)))
  · rintro rfl
    apply Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x => change ‖f.val.val x - f.val.val x‖ = 0; simp

omit [IsTopologicalGroup G] in
private theorem norm_continuous (f : A) : Continuous (N f.val) :=
  (centralCovariantNorm_isLocallyConstant χ hχ f.val f.property.1).continuous

/-- Only the product needs to descend, even for a nontrivial character. -/
def pairing (f h : A) : Q → ℂ :=
  Quotient.lift (fun x => conj (f.val.val x) * h.val.val x) (by
    intro x y hxy
    let z : Subgroup.center G := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
    have hz : (z : G) * x = y := by rw [z.property.comm x]; simp [z]
    have he (v : A) : v.val.val y = (χ z : ℂ) * v.val.val x := by
      rw [← hz]; exact v.val.property z x
    rw [he f, he h, map_mul, mul_mul_mul_comm, centralCharacter_conj_mul χ hχ, one_mul])

omit [IsTopologicalGroup G] in
private theorem pairing_self (f : A) (q : Q) : pairing χ hχ μ f f q = ((N f.val q ^ 2 : ℝ) : ℂ) := by
  induction q using Quotient.inductionOn with
  | h x => simpa only [pairing, Quotient.lift_mk, Complex.ofReal_pow, centralCovariantNorm_mk] using Complex.conj_mul' (f.val.val x)

omit [IsTopologicalGroup G] in
private theorem pairing_integrable (f h : A) : Integrable (pairing χ hχ μ f h) μ := by
  have hl : IsLocallyConstant (pairing χ hχ μ f h) := by
    intro s
    apply (isQuotientMap_quotient_mk'
      (s := QuotientGroup.leftRel (Subgroup.center G))).isCoinducing.isOpen_preimage.mp
    exact (f.property.1.comp₂ h.property.1 (fun a d => conj a * d)) s
  apply (f.property.2.integrable_mul h.property.2).mono' hl.continuous.aestronglyMeasurable
  apply Eventually.of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    change ‖conj (f.val.val x) * h.val.val x‖ ≤ ‖f.val.val x‖ * ‖h.val.val x‖
    simp

omit [IsTopologicalGroup G] in
private theorem integral_self (f : A) :
    (∫ q, pairing χ hχ μ f f q ∂μ) = ((∫ q, N f.val q ^ 2 ∂μ : ℝ) : ℂ) := by
  simp_rw [pairing_self]
  exact integral_ofReal

variable [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- The invariant integral form on the literal model, without assuming smoothness. -/
def form : InvariantPositiveForm (V := A) ρ where
  inner f h := ∫ q, pairing χ hχ μ f h q ∂μ
  conj_inner_symm f h := by
    rw [← integral_conj]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x => simp [pairing, mul_comm]
  re_inner_nonneg f := by
    rw [← integral_re (pairing_integrable χ hχ μ f f)]
    apply integral_nonneg
    intro q
    change 0 ≤ (pairing χ hχ μ f f q).re
    rw [pairing_self, Complex.ofReal_re]
    exact sq_nonneg _
  add_left f h j := by
    rw [← integral_add (pairing_integrable χ hχ μ f j) (pairing_integrable χ hχ μ h j)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change conj (f.val.val x + h.val.val x) * j.val.val x =
        conj (f.val.val x) * j.val.val x + conj (h.val.val x) * j.val.val x
      rw [map_add, add_mul]
  smul_left f h c := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change conj (c * f.val.val x) * h.val.val x = conj c * (conj (f.val.val x) * h.val.val x)
      rw [map_mul, mul_assoc]
  definite f hf := by
    rw [integral_self, Complex.ofReal_eq_zero] at hf
    have he := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg (N f.val q))
      f.property.2.integrable_sq).mp hf
    apply (ae_eq_iff χ hχ μ f 0).mp
    change N (f.val - 0) =ᵐ[μ] 0
    rw [sub_zero]
    exact he.mono fun q hq => sq_eq_zero_iff.mp hq
  invariant g f h := by
    have he : pairing χ hχ μ (ρ g f) (ρ g h) =
        fun q => pairing χ hχ μ f h (q * QuotientGroup.mk g) := by
      funext q
      induction q using Quotient.inductionOn
      rfl
    rw [he, integral_mul_right_eq_self]

local notation "B" => form χ hχ μ

theorem norm_formula (f : A) :
    ‖(B).toNormedCarrier f‖ = Real.sqrt (∫ q, N f.val q ^ 2 ∂μ) := by
  rw [InvariantPositiveForm.norm_toNormedCarrier]
  change Real.sqrt (∫ q, pairing χ hχ μ f f q ∂μ).re = _
  rw [integral_self, Complex.ofReal_re]

omit [μ.IsHaarMeasure] in
theorem image_iff (f : A) : (∃ v, ι v = f) ↔
    ∃ K : OpenSubgroup G, ∀ k : K, ∀ x : G, f.val.val (x * (k : G)) = f.val.val x := by
  change f ∈ (ι).range.toSubmodule ↔ _
  rw [centralL2ToLocallyConstant_range]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, fun k x => congrArg (fun F : A => F.val.val x) (hK k)⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, fun k => Subtype.ext (Subtype.ext (funext (hK k)))⟩

open CentralL2SmoothVectorsProof

variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
private theorem local_invariance (f : A) (C : Set Q) (ho : IsOpen C) (hc : IsCompact C) :
    ∃ K : OpenSubgroup G, ∀ x : G, (QuotientGroup.mk x : Q) ∈ C →
      ∀ k ∈ K, (QuotientGroup.mk (x * k) : Q) ∈ C ∧ f.val.val (x * k) = f.val.val x := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hp : Continuous π := QuotientGroup.continuous_mk
  have hx (q : C) : ∃ L : OpenSubgroup G, ∀ k ∈ L,
      π (q.val.out * k) ∈ C ∧ f.val.val (q.val.out * k) = f.val.val q.val.out := by
    let x := q.val.out
    have hq : π x ∈ C := by change (Quotient.mk _ q.val.out : Q) ∈ C; rw [Quotient.out_eq]; exact q.property
    have hu : {k : G | π (x * k) ∈ C ∧ f.val.val (x * k) = f.val.val x} ∈ 𝓝 (1 : G) := by
      apply ((ho.preimage (hp.comp (continuous_const.mul continuous_id))).inter
        ((f.property.1.isOpen_fiber (f.val.val x)).preimage
          (continuous_const.mul continuous_id))).mem_nhds
      change π (x * 1) ∈ C ∧ f.val.val (x * 1) = f.val.val x
      simp [hq]
    obtain ⟨L, _, hL⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 _ hu
    exact ⟨L, fun _ hk => hL hk⟩
  choose L hL using hx
  let U (q : C) := cosetImage (L q).toSubgroup q.val.out
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun q => isOpen_cosetImage (L q) _) (by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    have hm := mem_cosetImage_self (L ⟨q, hq⟩).toSubgroup q.out
    have heq : (QuotientGroup.mk q.out : Q) = q := Quotient.out_eq q
    rw [heq] at hm
    exact hm)
  refine ⟨s.inf L, ?_⟩
  intro x hxC k hk
  obtain ⟨q, hqs, d, hd, he⟩ := Set.mem_iUnion₂.mp (hs hxC)
  let y := q.val.out * d
  let z : Subgroup.center G := ⟨y⁻¹ * x, QuotientGroup.eq.mp he⟩
  have hzy : (z : G) * y = x := by rw [z.property.comm y]; simp [z]
  have hdk := (L q).mul_mem hd ((Finset.inf_le (f := L) hqs : s.inf L ≤ L q) hk)
  have hstep := hL q _ hdk
  rw [← mul_assoc] at hstep
  refine ⟨?_, ?_⟩
  · change π (x * k) ∈ C
    change π y = π x at he
    rw [map_mul, ← he, ← map_mul]
    exact hstep.1
  · rw [← hzy, mul_assoc]
    refine (f.val.property z (y * k)).trans (Eq.trans ?_ (f.val.property z y).symm)
    rw [show f.val.val (y * k) = f.val.val y from hstep.2.trans (hL q d hd).2.symm]

omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
private theorem cutoff (f : A) (C : Set Q) (ho : IsOpen C) (hc : IsCompact C) :
    ∃ v : CentralL2 χ hχ μ, ∀ x : G, eval _ _ v.val x =
      C.indicator (fun _ => f.val.val x) (QuotientGroup.mk x) := by
  classical
  obtain ⟨K, hK⟩ := local_invariance χ hχ μ f C ho hc
  let π := QuotientGroup.mk' (Subgroup.center G)
  let F (x : G) := if π x ∈ C then f.val.val x else 0
  have hcov (z : Subgroup.center G) (x : G) : F ((z : G) * x) = characterRepresentation χ z (F x) := by
    have hz : π z = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
    simp only [F, map_mul, hz, one_mul]
    split
    · exact f.val.property _ _
    · exact (map_zero _).symm
  have hfix (k : K) (x : G) : F (x * k.val) = F x := by
    by_cases hx : π x ∈ C
    · obtain ⟨h1, h2⟩ := hK x hx k.val k.property
      change π (x * k.val) ∈ C at h1
      simp only [F, hx, h1, ↓reduceIte, h2]
    · have hn : π (x * k.val) ∉ C := by
        intro h
        apply hx
        change (QuotientGroup.mk x : Q) ∈ C
        simpa only [mul_inv_cancel_right] using (hK _ h _ (K.inv_mem k.property)).1
      simp only [F, hn, hx, ↓reduceIte]
  let v := smoothFunctionOf _ _ F hcov K hfix
  have hv : centralNorm χ hχ v = C.indicator (N f.val) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change ‖F x‖ = C.indicator (N f.val) (π x)
      by_cases hx : π x ∈ C
      · rw [Set.indicator_of_mem hx]; simp only [F, hx, ↓reduceIte]; rfl
      · rw [Set.indicator_of_notMem hx]; simp [F, hx]
  refine ⟨⟨v, (mem_centralL2Submodule _ _ _ _).mpr (hv.symm ▸ f.property.2.indicator ho.measurableSet.nullMeasurableSet)⟩, ?_⟩
  intro x
  change F x = C.indicator (fun _ => f.val.val x) (π x)
  simp only [F, Set.indicator]

/-- A continuous square-integrable function is supported on only countably many
cosets of any compact open subgroup. No countability of the group is needed. -/
private theorem countable_cover {X : Type u} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [ν.IsOpenPosMeasure] {p : X → ℝ} (hp : Continuous p) (hi : Integrable (fun x => p x ^ 2) ν)
    (L : Subgroup X) (ho : IsOpen (L : Set X)) (hc : IsCompact (L : Set X)) :
    ∃ (I : Type u) (_ : Countable I) (S : I → Set X),
      (∀ i, IsOpen (S i)) ∧ (∀ i, IsCompact (S i)) ∧ ∀ x, p x ≠ 0 → ∃ i, x ∈ S i := by
  let : DiscreteTopology (X ⧸ L) := QuotientGroup.discreteTopology_iff.mpr ho
  let S (i : X ⧸ L) := (QuotientGroup.mk : X → X ⧸ L) ⁻¹' {i}
  have hso (i) : IsOpen (S i) := (isOpen_discrete _).preimage QuotientGroup.continuous_mk
  have hsc (i) : IsCompact (S i) := by
    induction i using Quotient.inductionOn with
    | h x =>
      have he : S (QuotientGroup.mk x) = (fun l => x * l) '' (L : Set X) := by
        ext y
        change (QuotientGroup.mk y : X ⧸ L) = QuotientGroup.mk x ↔ _
        rw [eq_comm, QuotientGroup.eq]
        constructor
        · exact fun h => ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩
        · rintro ⟨l, hl, rfl⟩; simpa
      rw [he]
      exact hc.image (continuous_const.mul continuous_id)
  let d (x : X) := ENNReal.ofReal (p x ^ 2)
  have hd : Continuous d := ENNReal.continuous_ofReal.comp (hp.pow 2)
  have : IsFiniteMeasure (ν.withDensity d) := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (p x))).mp hi.2).ne
  let I := {i | 0 < ν.withDensity d (S i)}
  have hI : I.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun i => (hso i).measurableSet) (by
      intro i j hij
      exact Set.disjoint_left.mpr fun x hx hy => hij ((show (QuotientGroup.mk x : X ⧸ L) = i
        from hx).symm.trans hy))
  refine ⟨I, hI.to_subtype, fun i => S i.val, fun i => hso _, fun i => hsc _, ?_⟩
  intro x hx
  have hmem : (QuotientGroup.mk x : X ⧸ L) ∈ I := by
    change 0 < ν.withDensity d (S (QuotientGroup.mk x))
    apply pos_iff_ne_zero.mpr
    rw [ne_eq, withDensity_apply_eq_zero hd.measurable]
    have ho' : IsOpen {y | d y ≠ 0} := isOpen_ne_fun hd continuous_const
    exact ((ho'.inter (hso (QuotientGroup.mk x))).measure_pos ν
      ⟨x, (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hx)).ne', rfl⟩).ne'
  exact ⟨⟨_, hmem⟩, rfl⟩

/-- Uniformly invariant functions are dense for the integral norm. -/
theorem dense : DenseRange ((B).toNormedCarrier.toLinearMap.comp (ι).toLinearMap) := by
  classical
  intro y
  obtain ⟨f, rfl⟩ := (B).toNormedCarrier.surjective y
  obtain ⟨K, hKc, _⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
    Topology.isLocallyProfinite_of_mathlib).2 Set.univ Filter.univ_mem
  let π := QuotientGroup.mk' (Subgroup.center G)
  let L := K.toSubgroup.map π
  have ho : IsOpen (L : Set Q) := QuotientGroup.isOpenMap_coe _ K.isOpen
  have hc : IsCompact (L : Set Q) := hKc.image QuotientGroup.continuous_mk
  obtain ⟨I, hI, S, hso, hsc, hs⟩ := countable_cover (norm_continuous χ hχ μ f)
    f.property.2.integrable_sq L ho hc
  let C (t : Finset I) := ⋃ i ∈ t, S i
  have hco (t) : IsOpen (C t) := isOpen_biUnion fun i _ => hso i
  have hcc (t) : IsCompact (C t) := t.finite_toSet.isCompact_biUnion fun i _ => hsc i
  choose v hv using fun t => cutoff χ hχ μ f (C t) (hco t) (hcc t)
  let D (t : Finset I) := ι (v t) - f
  have he (t q) : N (D t).val q = if q ∈ C t then 0 else N f.val q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change ‖eval _ _ (v t).val x - f.val.val x‖ = _
      rw [hv]
      by_cases hx : (QuotientGroup.mk x : Q) ∈ C t <;> simp [Set.indicator, hx]
  have ht : Tendsto (fun t => ∫ q, N (D t).val q ^ 2 ∂μ) atTop (𝓝 0) := by
    have hz : (∫ _ : Q, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hz]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => N f.val q ^ 2)
      (Eventually.of_forall fun t => (D t).property.2.integrable_sq.1) ?_
      f.property.2.integrable_sq ?_
    · refine Eventually.of_forall fun t => Eventually.of_forall fun q => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), he]
      split
      · simpa using sq_nonneg (N f.val q)
      · exact le_rfl
    · refine Eventually.of_forall fun q => tendsto_const_nhds.congr' ?_
      by_cases hq : N f.val q = 0
      · exact Eventually.of_forall fun t => by simp [he, hq]
      obtain ⟨i, hi⟩ := hs q hq
      filter_upwards [eventually_ge_atTop ({i} : Finset I)] with t ht
      have hm : q ∈ C t := Set.mem_iUnion₂.mpr ⟨i, ht (by simp), hi⟩
      simp [he, hm]
  refine mem_closure_of_tendsto (b := atTop) (f := fun t => (B).toNormedCarrier (ι (v t))) ?_
    (Eventually.of_forall fun t => ⟨v t, rfl⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← map_sub, norm_formula]
  simpa only [Real.sqrt_zero] using ht.sqrt

/-- Extend the isometry from the smooth model along its dense inclusion.
Equivariance passes to the extension by continuity of each operator. -/
theorem realization : ∃ T : (ρ).IntertwiningMap (b₀).completedRepresentation,
    IsCentralL2Realization χ hχ μ T := by
  let e := (B).toNormedCarrier.toLinearMap.comp (ι).toLinearMap
  have hd : DenseRange e := dense χ hχ μ
  have hn (v : CentralL2 χ hχ μ) : ‖(b₀).toHilbert v‖ = ‖e v‖ := by
    change _ = ‖(B).toNormedCarrier (ι v)‖
    rw [norm_formula, InvariantPositiveForm.norm_toHilbert, centralL2Form_inner_self,
      Complex.ofReal_re, ← centralCovariantNorm_eq_centralNorm]
    rfl
  let U := (b₀).toHilbert.extendOfIsometry hd hn
  have hu (v) : U (e v) = (b₀).toHilbert v :=
    LinearMap.extendOfIsometry_eq _ hd hn v
  let T : (ρ).IntertwiningMap (b₀).completedRepresentation :=
    { toLinearMap := U.toLinearMap.comp (B).toNormedCarrier.toLinearMap
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro f
        change U ((B).normedOperator g ((B).toNormedCarrier f)) =
          (b₀).completedLinearMap g (U ((B).toNormedCarrier f))
        refine hd.induction_on ((B).toNormedCarrier f) ?_ ?_
        · exact isClosed_eq (U.continuous.comp ((B).normedOperator g).continuous)
            (((b₀).completedLinearMap g).continuous.comp U.continuous)
        · intro v
          rw [hu v, InvariantPositiveForm.completedLinearMap_toHilbert]
          exact hu (centralL2Representation χ hχ μ g v) }
  refine ⟨T, U.injective.comp (B).toNormedCarrier.injective, ?_, ?_, hu⟩
  · apply (b₀).denseRange_toHilbert.mono
    rintro _ ⟨v, rfl⟩
    exact ⟨ι v, hu v⟩
  · intro f
    change ‖U ((B).toNormedCarrier f)‖ ^ 2 = _
    rw [U.norm_map, norm_formula, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

end CentralL2Comparison

open CentralL2Comparison

/-- The uniform right stabilizer criterion in the actual Hilbert completion. -/
theorem centralL2Comparison : CentralL2ComparisonStatement.{u} := by
  intro G _ _ _ _ _ _ χ hχ _ _ μ _ _ b i
  obtain ⟨T, hT⟩ := realization χ hχ μ
  have hw := centralL2SmoothVectors G χ hχ μ
  refine ⟨T, hT, ?_, image_iff χ hχ μ, ?_, ?_⟩
  · intro f h
    rw [ae_eq_iff χ hχ μ, hT.1.eq_iff]
  · intro f
    rw [hw]
    exact exists_congr fun v => by rw [← hT.2.2.2, hT.1.eq_iff]
  · intro w
    rw [hw]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨i v, hT.2.2.2 v, (image_iff χ hχ μ _).mp ⟨v, rfl⟩⟩
    · rintro ⟨f, rfl, hf⟩
      obtain ⟨v, rfl⟩ := (image_iff χ hχ μ _).mpr hf
      exact ⟨v, (hT.2.2.2 v).symm⟩

end Langlands.Renard.CompactRepresentation
