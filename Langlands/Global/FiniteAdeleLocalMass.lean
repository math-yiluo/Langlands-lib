import Langlands.Global.FiniteAdeleCoprime
import Langlands.Global.IntegralFiniteAdelePadicProduct
import Langlands.Global.RationalCompletionPrime
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Subring

/-! # Local masses for integral adelic shifts -/
noncomputable section
set_option autoImplicit false
open Function MeasureTheory NumberField IsDedekindDomain Filter Set Polynomial
open scoped Classical RestrictedProduct ENNReal
namespace Langlands.Global.FiniteAdeles

section
variable {R S : Type*} [CommRing R] [CommRing S] [MeasurableSpace R] [MeasurableAdd R]
    (μ : Measure R) [μ.IsAddLeftInvariant] (f : R →+* S)

theorem measure_fiber_add (x : R) (a : S) :
    μ {y | f y = f x + a} = μ {y | f y = a} := by
  rw [← measure_preimage_add μ x {y | f y = f x + a}]
  simp [preimage]

variable [IsProbabilityMeasure μ]

theorem measure_fiber_finite [Finite S] [Nontrivial S] (hf : Function.Surjective f)
    (hm : MeasurableSet {y | f y = 0}) (a : S) :
    μ {y | f y = a} = (Nat.card S : ℝ≥0∞)⁻¹ := by
  let := Fintype.ofFinite S
  have he (b : S) : {y | f y = b} = (fun y => (hf (-b)).choose + y) ⁻¹' {y | f y = 0} := by
    ext y
    simp [(hf (-b)).choose_spec, neg_add_eq_zero]
    exact eq_comm
  have he' (b : S) : μ {y | f y = b} = μ {y | f y = 0} := by
    rw [he,measure_preimage_add]
  have hu : (⋃ b : S, {y | f y = b}) = univ := by ext; simp
  have hd : Pairwise (Disjoint on fun b : S => {y | f y = b}) := by
    intro b c h
    exact Set.disjoint_left.mpr fun y hb hc => h ((show f y = b from hb).symm.trans hc)
  have ht := measure_iUnion (μ := μ) hd fun b => by
    rw [he]; exact hm.preimage (measurable_const_add _)
  simp only [hu,measure_univ,he',tsum_fintype,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card] at ht
  rw [he', ← one_div]
  exact (ENNReal.eq_div_iff (by exact_mod_cast Nat.card_pos.ne') (by simp)).mpr
    ht.symm

end

local notation "A" => FiniteAdeles ℚ
local notation "Z" => integralFiniteAdeles ℚ
local notation "V" => FinitePlace ℚ
variable (v : V)
local notation "O" => v.adicCompletionIntegers ℚ
local notation "K" => FiniteCompletion ℚ v
local notation "k" => IsLocalRing.ResidueField O

/-- Reduction of an integral finite adele at one place. -/
def residueAt : Z →+* k :=
  (IsLocalRing.residue O).comp ((Pi.evalRingHom (fun w : V => w.adicCompletionIntegers ℚ) v).comp
    (integralFiniteAdelesProductEquiv ℚ).symm.toRingHom)

theorem residueAt_surjective : Function.Surjective (residueAt v) := by
  intro a
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective a
  refine ⟨integralFiniteAdelesProductEquiv ℚ (Function.update 0 v b), ?_⟩
  change IsLocalRing.residue O (Function.update (0 : ∀ w : V, w.adicCompletionIntegers ℚ) v b v) = a
  rwa [Function.update_self]

private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩

variable (μ : Measure Z) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

theorem measure_residueAt (a : k) :
    μ {y | residueAt v y = a} = (Nat.card k : ℝ≥0∞)⁻¹ := by
  have : Finite k := (CompletionResidue.adicResidueZModEquiv v).toEquiv.finite_iff.mpr
    (by let : NeZero (Rat.HeightOneSpectrum.primesEquiv v).val :=
          ⟨(Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero⟩
        infer_instance)
  apply measure_fiber_finite μ (residueAt v) (residueAt_surjective v)
  let p := (Rat.HeightOneSpectrum.primesEquiv v).val
  have hK : IsClosed (IsLocalRing.maximalIdeal O : Set O) := by
    have he : (IsLocalRing.maximalIdeal O : Set O) = Set.range (fun t : O => (p : O) * t) := by
      rw [CompletionResidue.maximalIdeal_adicCompletionIntegers_rat]
      ext b
      exact Ideal.mem_span_singleton.trans (by simp [Set.mem_range,dvd_def,p,eq_comm])
    have : CompactSpace O := isCompact_iff_compactSpace.mp (isCompact_adicCompletionIntegers ℚ v)
    rw [he]
    exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
  let e := fun y : Z => (integralFiniteAdelesProductEquiv ℚ).symm y v
  have hc : Continuous e := (continuous_apply v).comp (continuous_integralFiniteAdelesProductEquiv_symm ℚ)
  change MeasurableSet {y | IsLocalRing.residue O (e y) = 0}
  simp only [IsLocalRing.residue_eq_zero_iff]
  exact (hK.preimage hc).measurableSet

/-- The probability of any fixed component is zero. -/
theorem measure_component (a : K) : μ {y : Z | y.val v = a} = 0 := by
  let f : Z →+* K := (RestrictedProduct.evalRingHom (fun w : V => FiniteCompletion ℚ w) v
    (B := fun w => w.adicCompletionIntegers ℚ) (𝓕 := cofinite)).comp (integralFiniteAdeles ℚ).subtype
  have hc : Continuous f := (RestrictedProduct.continuous_eval v).comp continuous_subtype_val
  let s := fun n : ℕ => {y : Z | f y = f n + a}
  have hd : Pairwise (Disjoint on s) := by
    intro n m h
    apply Set.disjoint_left.mpr
    intro y hn hm
    have he := add_right_cancel ((show f y = f n + a from hn).symm.trans hm)
    rw [map_natCast,map_natCast] at he
    apply h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ K).injective
    rwa [map_natCast,map_natCast]
  have ht := measure_iUnion (μ := μ) hd fun n => (isClosed_eq hc continuous_const).measurableSet
  have he (n : ℕ) : μ (s n) = μ {y : Z | y.val v = a} := measure_fiber_add μ f n a
  by_contra h
  simp only [he, ENNReal.tsum_const_eq_top_of_ne_zero h] at ht
  exact measure_ne_top μ _ ht

/-- The probability of a root is bounded by the degree times the largest
point mass. -/
theorem measure_eval_zero_le {X L : Type*} [MeasurableSpace X] (ν : Measure X)
    [Field L] (g : X → L) (P : L[X]) (hP : P.Monic) (c : ℝ≥0∞)
    (hc : ∀ a, ν {x | g x = a} ≤ c) :
    ν {x | P.eval (g x) = 0} ≤ P.natDegree * c := by
  have hs : {x | P.eval (g x) = 0} ⊆ ⋃ a ∈ P.roots.toFinset, {x | g x = a} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨g x, Multiset.mem_toFinset.mpr ((mem_roots hP.ne_zero).mpr hx),rfl⟩
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun a _ => hc a)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Multiset.toFinset_card_le _).trans (card_roots' P))) bot_le

/-- A monic polynomial over finite adeles almost surely has no zero at a
given place when evaluated at an integral shift. -/
theorem ae_eval_ne_zero (P : A[X]) (hP : P.Monic) :
    ∀ᵐ y : Z ∂μ, P.eval y.val v ≠ 0 := by
  let f : A →+* K := RestrictedProduct.evalRingHom (fun w : V => FiniteCompletion ℚ w) v
  have h := measure_eval_zero_le μ (fun y : Z => y.val v) (P.map f) (hP.map f) 0
    (fun a => (measure_component v μ a).le)
  rw [mul_zero] at h
  rw [ae_iff]
  simp only [not_not]
  change μ {y : Z | f (P.eval y.val) = 0} = 0
  simp only [← eval_map_apply]
  exact nonpos_iff_eq_zero.mp h

/-- The factor map from the finite adele ring to one completion. -/
abbrev componentHom : A →+* K :=
  RestrictedProduct.evalRingHom (fun w : V => FiniteCompletion ℚ w) v

private theorem measure_nonunit_of_integral (P : A[X]) (hP : P.Monic)
    (hi : (↑(P.map (componentHom v)).coeffs : Set K) ⊆ O) :
    μ {y : Z | Valued.v (P.eval y.val v) ≠ 1} ≤ P.natDegree * (Nat.card k : ℝ≥0∞)⁻¹ := by
  let Q := (P.map (componentHom v)).toSubring (O).toSubring hi
  have hQ : Q.Monic := (monic_toSubring _ _ _).mpr (hP.map _)
  let r := IsLocalRing.residue O
  have h := measure_eval_zero_le μ (residueAt v) (Q.map r) (hQ.map r) _
    (fun a => (measure_residueAt v μ a).le)
  have hd : (Q.map r).natDegree ≤ P.natDegree := by
    refine natDegree_map_le.trans ?_
    unfold Q
    rw [natDegree_toSubring]
    exact natDegree_map_le
  refine le_trans (measure_mono ?_) (h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hd) bot_le))
  intro y hy
  let z : O := ⟨y.val v,y.property v⟩
  change (Q.map r).eval (r z) = 0
  rw [eval_map_apply]
  by_contra hn
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn
  have he := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
  apply hy
  have heq : ((Q.eval z : O) : K) = P.eval y.val v := by
    change (O).toSubring.subtype (Q.eval z) = componentHom v (P.eval y.val)
    rw [← eval_map_apply,← eval_map_apply]
    unfold Q
    rw [map_toSubring]
    rfl
  rw [← heq]
  exact he

/-- Outside a finite set of places the probability of failing to be a
local unit is at most the degree divided by the residue cardinality. -/
theorem eventually_measure_nonunit (P : A[X]) (hP : P.Monic) :
    ∀ᶠ w : V in cofinite, μ {y : Z | Valued.v (P.eval y.val w) ≠ 1} ≤
      P.natDegree * ((Rat.HeightOneSpectrum.primesEquiv w).val : ℝ≥0∞)⁻¹ := by
  have hi : ∀ᶠ w : V in cofinite, ∀ i ∈ P.support,
      P.coeff i w ∈ w.adicCompletionIntegers ℚ :=
    P.support.eventually_all.mpr fun i _ => (P.coeff i).cofinite_mem_adicCompletionIntegers
  filter_upwards [hi] with w hw
  rw [← CompletionResidue.card_adicResidueField_rat]
  apply measure_nonunit_of_integral w μ P hP
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_coeffs_iff.mp ha
  rw [coeff_map]
  exact hw i (support_map_subset _ _ hi)

end Langlands.Global.FiniteAdeles
