import Langlands.Shimura.Unitary.UnitaryChartCentralizerTopology
import Langlands.Shimura.Unitary.KottwitzOrdinaryCayleyNeighborhood
import Langlands.Shimura.Unitary.SplitProfileInvolution

/-! # The multiplier-one Cayley chart -/

noncomputable section

open NumberField Topology
open scoped TensorProduct CategoryTheory.MonObj Valued

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange Langlands.HarmonicAnalysis KottwitzLocal KottwitzUnramified TraceFormula

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "F₀" => BaseField p
local notation "B" => (F₀ ⊗[ℚ] A)
local notation "σ₀" => D.rationalInvolution.baseChange F₀
local notation "I" => D.unitaryLocalInclusion (rationalPrimePlace p)
local notation "G" => D.rationalInvolution.Points F₀
local notation "multiplier" => AlgebraInvolution.Points.multiplier D.rationalInvolution F₀

private local instance : NontriviallyNormedField F₀ :=
  Valued.toNontriviallyNormedField F₀ (WithZero (Multiplicative ℤ))

private theorem base_natCast_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : F₀) ≠ 0 := by
  let : CharZero F₀ := charZero_of_injective_ringHom (algebraMap ℚ F₀).injective
  exact Nat.cast_ne_zero.mpr hm

private local instance : NeZero (2 : F₀) :=
  ⟨base_natCast_ne_zero (by decide : (2 : ℕ) ≠ 0)⟩

variable {u : UnitaryPoints p D} {d : ℕ}

private abbrev SimCentralizer (u : UnitaryPoints p D) :=
  twistedCentralizer (MonoidHom.id G) (I u)

private def centralizerInclusion (u : UnitaryPoints p D) :
    UnitaryCentralizer u →* SimCentralizer u where
  toFun x := ⟨I x.val, (mem_twistedCentralizer_id_iff _ _).mpr
    (((mem_unitaryCentralizer_iff _ _).mp x.2).map I)⟩
  map_one' := Subtype.ext (map_one I)
  map_mul' x y := Subtype.ext (map_mul I x.val y.val)

private theorem centralizerInclusion_isClosedEmbedding :
    IsClosedEmbedding (centralizerInclusion u) := by
  apply IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
  exact (D.unitaryLocalInclusion_isClosedEmbedding (rationalPrimePlace p)).comp
    (IsClosedEmbedding.subtypeVal (isClosed_twistedCentralizer_of_continuous
      (MonoidHom.id (UnitaryPoints p D)) continuous_id u))

private theorem centralizerInclusion_multiplier (x : UnitaryCentralizer u) :
    multiplier (centralizerInclusion u x).val = 1 := rfl

private theorem exists_centralizerInclusion (x : SimCentralizer u) (hx : multiplier x.val = 1) :
    ∃ y : UnitaryCentralizer u, centralizerInclusion u y = x := by
  obtain ⟨y, hy⟩ := (D.mem_range_unitaryLocalInclusion (rationalPrimePlace p) x.val).mpr hx
  have hcomm : Commute y u := by
    apply D.unitaryLocalInclusion_injective (rationalPrimePlace p)
    rw [map_mul, map_mul, hy]
    exact ((mem_twistedCentralizer_id_iff _ _).mp x.2).eq
  exact ⟨⟨y, (mem_unitaryCentralizer_iff _ _).mpr hcomm⟩, Subtype.ext hy⟩

private def simBasis (b : Fin d → B) : Fin (d + 1) → B × F₀ :=
  Fin.cons (algebraMap F₀ B (1 / 2), 1) (fun i => (b i, 0))

private theorem sum_simBasis (b : Fin d → B) (a : Fin (d + 1) → F₀) :
    ∑ i, a i • simBasis b i =
      (algebraMap F₀ B (a 0 / 2) + ∑ j : Fin d, a j.succ • b j, a 0) := by
  rw [Fin.sum_univ_succ]
  refine Prod.ext ?_ ?_
  · simp only [simBasis, Fin.cons_zero, Fin.cons_succ, Prod.fst_add, Prod.smul_mk,
      Prod.fst_sum]
    rw [Algebra.smul_def, ← map_mul, mul_one_div]
  · simp only [simBasis, Fin.cons_zero, Fin.cons_succ, Prod.snd_add, Prod.smul_mk,
      Prod.snd_sum, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, mul_one]

private theorem simBasis_spec {b : Fin d → B}
    (hb : IsTangentBasis (IsUnitaryTangent p D (unitaryUnit p D u)) b) :
    IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F₀) (I u) (simBasis b) := by
  constructor
  · intro j
    simp only [IsCentralizerTangent, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply,
      and_true]
    refine Fin.cases ?_ (fun i => ?_) j
    · change algebraMap F₀ B (1 / 2) + (σ₀) (algebraMap F₀ B (1 / 2)) =
        algebraMap F₀ B 1 ∧ Commute (unitaryUnit p D u).val (algebraMap F₀ B (1 / 2))
      refine ⟨?_, (Algebra.commutes _ _).symm⟩
      rw [AlgebraInvolution.apply_algebraMap, ← map_add]
      exact congrArg (algebraMap F₀ B)
        (by rw [← add_div, one_add_one_eq_two, div_self two_ne_zero])
    · simp only [simBasis, Fin.cons_succ, map_zero]
      change IsUnitaryTangent p D (unitaryUnit p D u) (b i)
      exact hb.1 i
  · intro z hz
    simp only [IsCentralizerTangent, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply,
      and_true] at hz
    change z.1 + (σ₀) z.1 = algebraMap F₀ B z.2 ∧
      (unitaryUnit p D u).val * z.1 = z.1 * (unitaryUnit p D u).val at hz
    let s := algebraMap F₀ B (z.2 / 2)
    have hs : s + s = algebraMap F₀ B z.2 := by
      change algebraMap F₀ B (z.2 / 2) + algebraMap F₀ B (z.2 / 2) = algebraMap F₀ B z.2
      rw [← map_add]
      exact congrArg (algebraMap F₀ B)
        (by rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero])
    have htan : IsUnitaryTangent p D (unitaryUnit p D u) (z.1 - s) := by
      refine ⟨?_, ?_⟩
      · rw [(σ₀).linear.map_sub, show (σ₀) s = s from AlgebraInvolution.apply_algebraMap _ _]
        calc
          z.1 - s + ((σ₀) z.1 - s) = (z.1 + (σ₀) z.1) - (s + s) := by abel
          _ = 0 := by rw [hz.1, hs, sub_self]
      · rw [mul_sub, sub_mul, hz.2, Algebra.commutes]
    obtain ⟨a, ha, hau⟩ := hb.2 (z.1 - s) htan
    refine ⟨Fin.cons z.2 a, ?_, ?_⟩
    · change z = ∑ i, (Fin.cons z.2 a : Fin (d + 1) → F₀) i • simBasis b i
      rw [sum_simBasis, Fin.cons_zero]
      exact Prod.ext (eq_add_of_sub_eq' ha) rfl
    · intro a' h
      rw [sum_simBasis] at h
      have hzero : z.2 = a' 0 := congrArg Prod.snd h
      have htail : Fin.tail a' = a := hau _ (by
        have hfst := congrArg Prod.fst h
        change z.1 = algebraMap F₀ B (a' 0 / 2) + ∑ j : Fin d, a' j.succ • b j at hfst
        change z.1 - s = ∑ j : Fin d, a' j.succ • b j
        rw [hfst, show s = algebraMap F₀ B (a' 0 / 2) from
          congrArg (fun q : F₀ => algebraMap F₀ B (q / 2)) hzero,
          add_sub_cancel_left])
      rw [← Fin.cons_self_tail a', ← hzero, htail]

private def padCoords (d : ℕ) : (Fin d → F₀) →ₗ[F₀] (Fin (d + 1) → F₀) where
  toFun a := Fin.cons (0 : F₀) a
  map_add' a b := by
    funext j
    cases j using Fin.cases <;> simp
  map_smul' q a := by
    funext j
    cases j using Fin.cases <;> simp

private theorem norm_padCoords (a : Fin d → F₀) : ‖padCoords d a‖ = ‖a‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (Fin.cases ?_ fun j => ?_)
    · change ‖(0 : F₀)‖ ≤ ‖a‖
      simpa only [norm_zero] using norm_nonneg a
    · exact norm_le_pi_norm a j
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      norm_le_pi_norm (padCoords d a) j.succ

/-- The unitary Cayley relation in linear coordinates on the reference centralizer. -/
def unitaryCayleyRelation (b : Fin d → B) (a : Fin d → F₀) (x : UnitaryCentralizer u) : Prop :=
  IsCayleyUnit (∑ i, a i • b i) (unitaryUnit p D x.val)

private def simCayleyRelation (b : Fin d → B) (a : Fin (d + 1) → F₀) (x : SimCentralizer u) :
    Prop :=
  IsCayleyPoint (∑ i, a i • simBasis b i) x.val

private theorem exists_simCayleyChart {b : Fin d → B}
    (hcomm : ∀ a ∈ Subalgebra.centralizer F₀ {(I u).val.1.val},
      ∀ a' ∈ Subalgebra.centralizer F₀ {(I u).val.1.val}, Commute a a')
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F₀) (I u) (simBasis b)) :
    (∃ r > 0, IsUltrametricGroupChart (simCayleyRelation (u := u) b) r) ∧
      (∀ X : Set (Fin (d + 1) → F₀), IsCompact X →
        (∀ a ∈ X, ∃ g, simCayleyRelation (u := u) b a g) →
        IsCompact (chartImage (simCayleyRelation (u := u) b) X)) ∧
      (∀ ρ > 0, chartImage (simCayleyRelation (u := u) b) (Metric.closedBall 0 ρ) ∈
        𝓝 (1 : SimCentralizer u)) := by
  let x := I u
  let : Module.Finite ℚ A := D.finite_rat
  let τ := D.involution.linear.toAddHom
  have hτ : IsUnitaryInvolution (cmConjugation E K) τ :=
    ⟨τ.map_add, D.involution.map_mul, D.involution.involutive, D.onCenter⟩
  -- The action through K supplies the scalar tower for the rational Cayley chart.
  let : Algebra E A := Algebra.compHom A (algebraMap E K)
  let : IsScalarTower E K A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ E A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let σ := SecondKindInvolution.ofUnitaryInvolution τ hτ
  exact ⟨exists_isUltrametricGroupChart_cayley_base (σ := σ) x hcomm hb,
    fun X hX hpoints => isCompact_chartImage_cayley_base (σ := σ) x (simBasis b) hX hpoints,
    fun ρ hρ => chartImage_cayley_base_mem_nhds_one (σ := σ) x hb hρ⟩

private theorem simCayleyRelation_pad_iff (b : Fin d → B) (a : Fin d → F₀)
    (x : UnitaryCentralizer u) :
    simCayleyRelation b (padCoords d a) (centralizerInclusion u x) ↔ unitaryCayleyRelation b a x := by
  rw [simCayleyRelation, sum_simBasis]
  simp only [padCoords, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
    zero_div, map_zero, zero_add]
  have hmul : ((centralizerInclusion u x).val.1.2 : F₀) = 1 := rfl
  have hu : (centralizerInclusion u x).val.1.1 = unitaryUnit p D x.val := rfl
  simp only [IsCayleyPoint, unitaryCayleyRelation, IsCayleyUnit, zero_div, map_zero, sub_zero,
    add_zero, one_smul, one_pow, hmul, hu, and_true]

private theorem eq_pad_of_cayley_multiplier_one {b : Fin d → B} {a : Fin (d + 1) → F₀}
    {x : SimCentralizer u} (ha : ‖a‖ < ‖(4 : F₀)‖)
    (hx : multiplier x.val = 1) (hc : simCayleyRelation b a x) :
    a = padCoords d (Fin.tail a) := by
  have hm : (x.val.1.2 : F₀) = cayleyS (∑ i, a i • simBasis b i) ^ 2 := hc.2.2
  change x.val.1.2 = 1 at hx
  rw [cayleyS, sum_simBasis, hx, Units.val_one] at hm
  have hsq : (1 + a 0 / 2) ^ 2 = (1 : F₀) ^ 2 := by rw [one_pow, ← hm]
  have hzero : a 0 = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · have hdiv : a 0 / 2 = 0 := by linear_combination h
      simpa only [zero_mul] using (div_eq_iff two_ne_zero).mp hdiv
    · have hdiv : a 0 / 2 = -2 := by linear_combination h
      have hfour : a 0 = -4 := ((div_eq_iff two_ne_zero).mp hdiv).trans (by ring)
      have hle := norm_le_pi_norm a 0
      rw [hfour, norm_neg] at hle
      exact (not_lt_of_ge hle ha).elim
  change a = Fin.cons 0 (Fin.tail a)
  rw [← hzero, Fin.cons_self_tail]

/-- On a sufficiently small ball the unitary chart is an ultrametric group chart. The
Cayley images of compact coordinate sets are compact, and positive-radius balls give
identity neighbourhoods. -/
theorem exists_unitaryCayleyChart
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable) {b : Fin d → B}
    (hb : IsTangentBasis (IsUnitaryTangent p D (unitaryUnit p D u)) b) :
    ∃ r > 0, IsUltrametricGroupChart (unitaryCayleyRelation (u := u) b) r ∧
      (∀ X : Set (Fin d → F₀), IsCompact X → X ⊆ Metric.closedBall 0 r →
        IsCompact (chartImage (unitaryCayleyRelation (u := u) b) X)) ∧
      (∀ ρ, 0 < ρ → ρ ≤ r →
        chartImage (unitaryCayleyRelation (u := u) b) (Metric.closedBall 0 ρ) ∈
          𝓝 (1 : UnitaryCentralizer u)) := by
  let i := centralizerInclusion u
  let J := padCoords (p := p) d
  have hcomm a (ha : a ∈ Subalgebra.centralizer F₀ {(I u).val.1.val})
      b' (hb' : b' ∈ Subalgebra.centralizer F₀ {(I u).val.1.val}) : Commute a b' :=
    commute_of_chart_regular c hreg
      ((Subalgebra.mem_centralizer_iff _).mp ha _ rfl)
      ((Subalgebra.mem_centralizer_iff _).mp hb' _ rfl)
  have hB := simBasis_spec hb
  obtain ⟨⟨r₀, hr₀, hR⟩, hsimCompact, hsimNhds⟩ := exists_simCayleyChart hcomm hB
  let r := min r₀ (‖(4 : F₀)‖ / 2)
  have hfour : 0 < ‖(4 : F₀)‖ := norm_pos_iff.mpr
    (base_natCast_ne_zero (by decide : (4 : ℕ) ≠ 0))
  have hr : 0 < r := lt_min hr₀ (half_pos hfour)
  have hle : r ≤ r₀ := min_le_left _ _
  have hlt : r < ‖(4 : F₀)‖ := (min_le_right _ _).trans_lt (half_lt_self hfour)
  have hpad (a : Fin d → F₀) (x : UnitaryCentralizer u) :
      simCayleyRelation b (J a) (i x) ↔ unitaryCayleyRelation b a x :=
    simCayleyRelation_pad_iff b a x
  have hlift {a : Fin (d + 1) → F₀} {x : UnitaryCentralizer u}
      (ha : ‖a‖ ≤ r) (hc : simCayleyRelation b a (i x)) :
      a = J (Fin.tail a) :=
    eq_pad_of_cayley_multiplier_one (ha.trans_lt hlt) (centralizerInclusion_multiplier x) hc
  have hJnorm (a : Fin d → F₀) : ‖J a‖ = ‖a‖ := norm_padCoords a
  have hnorm (a : Fin d → F₀) (ha : ‖a‖ ≤ r) : ‖J a‖ ≤ r₀ := by
    rw [hJnorm]
    exact ha.trans hle
  refine ⟨r, hr, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx⟩ := hR.exists_point (J a) (hnorm a ha)
    have hm : (x.val.1.2 : F₀) = cayleyS (∑ i, (J a) i • simBasis b i) ^ 2 := hx.2.2
    rw [cayleyS, sum_simBasis] at hm
    have hm' : (x.val.1.2 : F₀) = 1 := by
      simpa [J, padCoords] using hm
    obtain ⟨y, rfl⟩ := exists_centralizerInclusion x (Units.ext hm')
    exact ⟨y, (hpad a y).mp hx⟩
  · intro a a' x ha ha' hx hx'
    have h := hR.injective (J a) (J a') (i x) (hnorm a ha) (hnorm a' ha')
      ((hpad a x).mpr hx) ((hpad a' x).mpr hx')
    exact congrArg Fin.tail h
  · intro a a' x x' ha ha' hx hx'
    obtain ⟨w, hw, hdev⟩ := hR.mul (J a) (J a') (i x) (i x') (hnorm a ha) (hnorm a' ha')
      ((hpad a x).mpr hx) ((hpad a' x').mpr hx')
    change simCayleyRelation b w (i x * i x') at hw
    rw [← map_mul] at hw
    rw [← map_add, hJnorm] at hdev
    have hsum : ‖a + a'‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ha')
    have hw' : ‖w‖ ≤ r := by
      rw [← sub_add_cancel w (J (a + a'))]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [hJnorm]
      exact max_le (hdev.trans ha') hsum
    have hwEq := hlift hw' hw
    rw [hwEq] at hw hdev
    rw [← map_sub, hJnorm] at hdev
    exact ⟨Fin.tail w, (hpad _ _).mp hw, hdev⟩
  · intro a a' x x' ha ha' hx hx'
    obtain ⟨w, hw, hdev⟩ := hR.inv_mul (J a) (J a') (i x) (i x') (hnorm a ha) (hnorm a' ha')
      ((hpad a x).mpr hx) ((hpad a' x').mpr hx')
    change simCayleyRelation b w ((i x)⁻¹ * i x') at hw
    rw [← map_inv, ← map_mul] at hw
    rw [← map_sub, hJnorm] at hdev
    have hdiff : ‖a' - a‖ ≤ r := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' (by rwa [norm_neg]))
    have hw' : ‖w‖ ≤ r := by
      rw [← sub_add_cancel w (J (a' - a))]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [hJnorm]
      exact max_le (hdev.trans hdiff) hdiff
    have hwEq := hlift hw' hw
    rw [hwEq] at hw hdev
    rw [← map_sub, hJnorm] at hdev
    exact ⟨Fin.tail w, (hpad _ _).mp hw, hdev⟩
  · intro X hX hXr
    have hJ : Continuous J := IsModuleTopology.continuous_of_linearMap J
    have hcompact := hsimCompact (J '' X) (hX.image hJ)
      (fun a ha => by
        obtain ⟨z, hz, rfl⟩ := ha
        exact hR.exists_point (J z) (hnorm z (mem_closedBall_zero_iff.mp (hXr hz))))
    have hi := centralizerInclusion_isClosedEmbedding (u := u)
    have heq : chartImage (unitaryCayleyRelation (u := u) b) X =
        i ⁻¹' chartImage (simCayleyRelation b) (J '' X) := by
      ext x
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨J a, ⟨a, ha, rfl⟩, (hpad a x).mpr hx⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, (hpad a x).mp hx⟩
    rw [heq]
    exact hi.isCompact_preimage hcompact
  · intro ρ hρ hρr
    have hi := centralizerInclusion_isClosedEmbedding (u := u)
    have hn := hsimNhds ρ hρ
    have hcont : Continuous i := hi.continuous
    have hpre :
        i ⁻¹' chartImage (simCayleyRelation b) (Metric.closedBall 0 ρ) ∈
          𝓝 (1 : UnitaryCentralizer u) := by
      apply hcont.continuousAt.preimage_mem_nhds
      rw [map_one]
      exact hn
    refine Filter.mem_of_superset hpre fun x ⟨a, ha, hx⟩ => ?_
    have har : ‖a‖ ≤ r := (mem_closedBall_zero_iff.mp ha).trans hρr
    obtain h := hlift har hx
    rw [h] at ha hx
    exact ⟨Fin.tail a, by simpa only [mem_closedBall_zero_iff, hJnorm] using ha,
      (hpad _ _).mp hx⟩

end Langlands.Shimura.UnitaryFundamentalLemma
