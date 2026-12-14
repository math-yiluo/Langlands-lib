import Langlands.Global.FiniteAdeleLocalMass
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.PSeries

/-! # Generic coprimality from two independent adelic shifts -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure NumberField Filter Set Polynomial
open scoped Classical RestrictedProduct ENNReal
namespace Langlands.Global.FiniteAdeles

local notation "A" => FiniteAdeles ℚ
local notation "Z" => integralFiniteAdeles ℚ
local notation "V" => FinitePlace ℚ
private local instance : T2Space A := inferInstanceAs
  (T2Space (Πʳ v : V, [FiniteCompletion ℚ v, v.adicCompletionIntegers ℚ]))
private local instance : SecondCountableTopology A := finiteAdeles_secondCountableTopology ℚ
private local instance : LocallyCompactSpace A := finiteAdeles_locallyCompactSpace ℚ
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_integralFiniteAdeles ℚ)

section
variable (μ : Measure Z) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

/-- Simultaneous failures of the two unit conditions. -/
def commonNonunit (P Q : A[X]) (v : V) : Set (Z × Z) :=
  {s : Z | Valued.v (P.eval s.val v) ≠ 1} ×ˢ {t : Z | Valued.v (Q.eval t.val v) ≠ 1}

theorem tsum_commonNonunit_ne_top (P Q : A[X]) (hP : P.Monic) (hQ : Q.Monic) :
    ∑' v : V, (μ.prod μ) (commonNonunit P Q v) ≠ ∞ := by
  let p := fun v : V => (Rat.HeightOneSpectrum.primesEquiv v).val
  have hinj : Function.Injective p := Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  have hs := ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective hinj).mul_left
    ((P.natDegree : ℝ) * Q.natDegree)
  have ht : Summable fun v : V => ((μ.prod μ) (commonNonunit P Q v)).toReal := by
    apply Summable.of_norm_bounded_eventually hs
    filter_upwards [eventually_measure_nonunit μ P hP, eventually_measure_nonunit μ Q hQ] with v hv hw
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,commonNonunit,prod_prod]
    have hn : ((p v : ℝ≥0∞))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by
      exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hn)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hn)) (mul_le_mul' hv hw)
    rw [ENNReal.toReal_mul]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at he
    refine he.trans_eq ?_
    simp only [Function.comp_apply,p, sq, mul_inv]
    ring
  have hu := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) ht
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
  rw [← hu]
  exact ENNReal.ofReal_ne_top

/-- Independent integral shifts give coprime values almost surely. -/
theorem ae_isCoprime_eval (P Q : A[X]) (hP : P.Monic) (hQ : Q.Monic) :
    ∀ᵐ z : Z × Z ∂μ.prod μ, IsCoprime (P.eval z.1.val) (Q.eval z.2.val) := by
  have : Countable V := Rat.HeightOneSpectrum.primesEquiv.injective.countable
  have hz : ∀ᵐ s : Z ∂μ, ∀ v : V, P.eval s.val v ≠ 0 :=
    ae_all_iff.mpr fun v => ae_eval_ne_zero v μ P hP
  filter_upwards [quasiMeasurePreserving_fst.ae hz,
    ae_finite_setOfPred_mem (tsum_commonNonunit_ne_top μ P Q hP hQ)] with z hz ht
  apply isCoprime_of_local _ _ (fun v => .inl (hz v))
  filter_upwards [ht.eventually_cofinite_notMem] with v hv
  by_contra! h
  exact hv h

end

private theorem measurableSet_isCoprime_comp {R E : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] [SigmaCompactSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] [MeasurableSpace E] {f g : E → R}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | IsCoprime (f x) (g x)} :=
  (measurableSet_isCoprime (R := R)).preimage (hf.prodMk hg)

/-- If two functions become monic in separate integral shift parameters,
their values are coprime almost everywhere for invariant measure. -/
theorem ae_isCoprime_of_shifts {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (ν : Measure E) [ν.IsAddLeftInvariant] [SFinite ν]
    (f g : E → A) (hf : Measurable f) (hg : Measurable g)
    (lift : Z × Z → E) (hl : Measurable lift)
    (h : ∀ x : E, ∃ P Q : A[X], P.Monic ∧ Q.Monic ∧ ∀ z : Z × Z,
      f (lift z + x) = P.eval z.1.val ∧ g (lift z + x) = Q.eval z.2.val) :
    ∀ᵐ x ∂ν, IsCoprime (f x) (g x) := by
  let μ : Measure Z := addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨addHaarMeasure_self⟩
  have hm : MeasurableSet {x | IsCoprime (f x) (g x)} :=
    measurableSet_isCoprime_comp hf hg
  have hm' : MeasurableSet {w : E × (Z × Z) |
      IsCoprime (f (lift w.2 + w.1)) (g (lift w.2 + w.1))} :=
    hm.preimage ((hl.comp measurable_snd).add measurable_fst)
  have he : ∀ᵐ x ∂ν, ∀ᵐ z ∂μ.prod μ, IsCoprime (f (lift z + x)) (g (lift z + x)) := by
    apply ae_of_all
    intro x
    obtain ⟨P,Q,hP,hQ,hx⟩ := h x
    filter_upwards [ae_isCoprime_eval μ P Q hP hQ] with z hz
    rwa [(hx z).1,(hx z).2]
  obtain ⟨z,hz⟩ := ((ae_ae_comm hm').mp he).exists
  have ht := measurePreserving_add_left ν (lift z)
  rw [← ht.map_eq]
  exact (ae_map_iff ht.measurable.aemeasurable hm).mpr hz

end Langlands.Global.FiniteAdeles
