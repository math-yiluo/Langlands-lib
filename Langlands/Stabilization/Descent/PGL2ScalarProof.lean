import Langlands.Stabilization.Descent.PGL2Scalar
import Langlands.Analysis.Local.QuotientConjugateProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Padics.ProperSpace

/-! # Unfolding the scalar fibre of the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Langlands.QuotientIntegration Matrix MeasureTheory Topology
open Matrix.ProjGenLinGroup (mk mk_surjective mk_eq_mk_iff mk_scalar)

namespace PGL2Involution

section Algebra

variable {k : Type} [Field k]

private lemma scalar_conjugate (c : kˣ) (x y : GL2 k) :
    x * (GeneralLinearGroup.scalar (Fin 2) c * y) * x⁻¹ =
      GeneralLinearGroup.scalar (Fin 2) c * (x * y * x⁻¹) := by
  rw [← mul_assoc x, ← GeneralLinearGroup.scalar_commute, mul_assoc, mul_assoc, mul_assoc]

private lemma at_rat (r : ℚˣ) : atField ℚ r = r := by
  apply Units.ext
  change algebraMap ℚ ℚ r.val = _
  rfl

private lemma sign_pair (i : PGL2InvolutionStatement) (r s : ℚˣ) :
    IsConj (lift ℚ r) (lift ℚ s) ↔ r = s ∨ r = -s := by
  simp only [lift, at_rat]
  constructor
  · intro h
    have hd := isConj_iff_eq.mp (GeneralLinearGroup.det.map_isConj h)
    have hs : r ^ 2 = s ^ 2 := by simpa [GeneralLinearGroup.det_scalar] using hd
    have he : (r : ℚ) ^ 2 = (s : ℚ) ^ 2 := by simpa using congrArg Units.val hs
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp (fun h => Units.ext h) (fun h => Units.ext h)
  · rintro (rfl | rfl)
    · exact IsConj.refl _
    · apply IsConj.symm
      refine isConj_iff.mpr ⟨reflection ℚ, ?_⟩
      rw [scalar_conjugate, (i ℚ).2.2.2.2.1, ← mul_assoc, ← map_mul, mul_neg_one]

private lemma positive_lift (i : PGL2InvolutionStatement) (g : GL2 ℚ) :
    Stable ℚ (epsilon ℚ) (mk g) ↔ ∃! r : ℚˣ, 0 < (r : ℚ) ∧ IsConj (lift ℚ r) g := by
  have h := (i ℚ).2.2.2.2.2.2.2 0 (by norm_num)
  rw [← h.1 rfl, h.2.2, h.1 rfl]
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := isConj_iff.mp hc
    obtain ⟨y, rfl⟩ := mk_surjective x
    rw [epsilon, ← map_inv, ← map_mul, ← map_mul] at hx
    obtain ⟨r, hr⟩ := mk_eq_mk_iff.mp hx
    have hrg : IsConj (lift ℚ r) g := by
      refine isConj_iff.mpr ⟨y, ?_⟩
      rw [lift, at_rat, scalar_conjugate, GeneralLinearGroup.scalar_commute, hr]
    have hex : ∃ s : ℚˣ, 0 < (s : ℚ) ∧ IsConj (lift ℚ s) g := by
      rcases lt_or_gt_of_ne r.ne_zero with hneg | hpos
      · exact ⟨-r, neg_pos.mpr hneg, ((sign_pair i _ _).mpr (Or.inr rfl)).trans hrg⟩
      · exact ⟨r, hpos, hrg⟩
    obtain ⟨s, hs, hsg⟩ := hex
    refine ⟨s, ⟨hs, hsg⟩, ?_⟩
    rintro t ⟨ht, htg⟩
    exact ((sign_pair i t s).mp (htg.trans hsg.symm)).resolve_right fun e => by
      rw [e] at ht
      exact (neg_neg_of_pos hs).not_ge ht.le
  · rintro ⟨r, ⟨_, hr⟩, _⟩
    simpa only [lift, map_mul, mk_scalar, one_mul, epsilon] using mk.map_isConj hr

private lemma scalar_centralizer [CharZero k] (r : ℚˣ) :
    Subgroup.centralizer ({lift k r} : Set (GL2 k)) = upstairs k := by
  ext g
  rw [upstairs, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    lift, mul_assoc, ← mul_assoc g, ← GeneralLinearGroup.scalar_commute, mul_assoc,
    mul_right_inj]

end Algebra

private lemma integral_det (p : Primes) (g : GL2 (FieldAt p)) (h : integralAt p g) :
    ‖(GeneralLinearGroup.det g).val‖ = 1 := by
  have bound (A : Matrix (Fin 2) (Fin 2) (FieldAt p)) (ha : ∀ i j, ‖A i j‖ ≤ 1) :
      ‖A.det‖ ≤ 1 := by
    rw [det_fin_two, sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_neg, norm_mul, norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (ha _ _)).trans (ha _ _))
      ((mul_le_of_le_one_left (norm_nonneg _) (ha _ _)).trans (ha _ _))
  refine le_antisymm (bound _ h.1) ?_
  have hi : ‖(GeneralLinearGroup.det g⁻¹).val‖ ≤ 1 := bound _ h.2
  rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr (GeneralLinearGroup.det g).ne_zero)] at hi

private lemma outside_level (p : Primes) (r : ℚˣ) :
    (∃ g, integralAt p (g⁻¹ * lift (FieldAt p) r * g)) ↔
      ‖(atField (FieldAt p) r).val‖ = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    have hd := integral_det p _ hg
    have he : GeneralLinearGroup.det (M (FieldAt p)) = 1 := by
      apply Units.ext
      change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (FieldAt p)).det = 1
      simp [det_fin_two]
    rw [map_mul, map_mul, map_inv, mul_comm _ (GeneralLinearGroup.det g),
      ← mul_assoc, mul_inv_cancel, one_mul, lift, map_mul, he, mul_one,
      GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val, norm_pow] at hd
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp hd
  · intro hr
    refine ⟨1, ?_⟩
    rw [inv_one, one_mul, mul_one, lift]
    have hM : (M (FieldAt p)).val = !![0, -1; 1, 0] := rfl
    have hi : ((M (FieldAt p))⁻¹).val = !![0, 1; -1, 0] := by
      change (!![0, 1; ((↑((-1 : (FieldAt p)ˣ)⁻¹)) : FieldAt p), 0]) = _
      simp
    constructor
    · intro i j
      rw [Units.val_mul, GeneralLinearGroup.coe_scalar, hM]
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_fin_two, hr]
    · intro i j
      change ‖((GeneralLinearGroup.scalar (Fin 2) (atField (FieldAt p) r) *
        M (FieldAt p))⁻¹).val i j‖ ≤ 1
      rw [_root_.mul_inv_rev, ← map_inv, Units.val_mul, hi, GeneralLinearGroup.coe_scalar]
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_fin_two, hr]

private lemma at_val {k : Type} [Field k] [CharZero k] (r : ℚˣ) :
    (atField k r).val = (r.val : k) := by
  change algebraMap ℚ k r.val = _
  simp

private lemma rational_unit {x : ℚ} (hx : 0 < x)
    (h : ∀ p : Primes, ‖(x : FieldAt p)‖ = 1) : x = 1 := by
  have both (p : ℕ) (hp : p.Prime) : ¬p ∣ x.num.natAbs ∧ ¬p ∣ x.den := by
    let : Fact p.Prime := ⟨hp⟩
    have he := h ⟨p, hp⟩
    change ‖(x : ℚ_[p])‖ = 1 at he
    have hd : (x.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    rw [Rat.cast_def, norm_div, div_eq_iff (norm_ne_zero_iff.mpr hd), one_mul,
      ← norm_natAbs] at he
    have hdiv : p ∣ x.num.natAbs ↔ p ∣ x.den := by
      rw [← Padic.norm_natCast_lt_one_iff (p := p), he, Padic.norm_natCast_lt_one_iff]
    have hn : ¬p ∣ x.num.natAbs := fun hn =>
      hp.ne_one ((x.reduced.of_dvd_left hn).eq_one_of_dvd (hdiv.mp hn))
    exact ⟨hn, mt hdiv.mpr hn⟩
  have hn := Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp => (both p hp).1
  have hd := Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp => (both p hp).2
  have hpos := Rat.num_pos.mpr hx
  have he : x.num = 1 := by omega
  rw [← Rat.num_div_den x, he, hd]
  norm_num

/-- Prescribe the norms on the chosen primes, keeping all other valuations zero. -/
private lemma norm_partition (S : Finset Primes) (c : ∀ p : ↥S, (FieldAt p.val)ˣ) :
    ∃! r : Lifts S, ∀ p : ↥S, ‖(atField (FieldAt p.val) r.val).val‖ = ‖(c p).val‖ := by
  let n (p : ↥S) := (c p).val.valuation
  let a : ℚ := ∏ p : ↥S, (p.val.val : ℚ) ^ n p
  have ha : 0 < a := Finset.prod_pos fun p _ =>
    zpow_pos (Nat.cast_pos.mpr p.val.property.pos) _
  have hn (q : Primes) : ‖(a : FieldAt q)‖ =
      ∏ p : ↥S, ‖(p.val.val : FieldAt q) ^ n p‖ := by
    simp only [a, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, norm_prod]
  have away (q : Primes) (p : ↥S) (hne : q ≠ p.val) :
      ‖(p.val.val : FieldAt q) ^ n p‖ = 1 := by
    have ho := (Nat.coprime_primes q.property p.val.property).mpr
      (fun e => hne (Subtype.ext e))
    rw [norm_zpow, Padic.norm_natCast_eq_one_iff.mpr ho, one_zpow]
  have hout (q : Primes) (hq : q ∉ S) : ‖(a : FieldAt q)‖ = 1 := by
    rw [hn]
    exact Finset.prod_eq_one fun p _ => away q p (fun e => hq (e.symm ▸ p.property))
  have hin (p : ↥S) : ‖(a : FieldAt p.val)‖ = ‖(c p).val‖ := by
    rw [hn, Finset.prod_eq_single_of_mem p (Finset.mem_univ _)]
    · rw [Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (c p).ne_zero]
    · exact fun q _ hne => away _ q (fun e => hne (Subtype.ext e.symm))
  let r : ℚˣ := Units.mk0 a ha.ne'
  refine ⟨⟨r, ha, fun q hq => (congrArg norm (at_val r)).trans (hout q hq)⟩,
    fun p => (congrArg norm (at_val r)).trans (hin p), ?_⟩
  intro s hs
  have he : s.val.val / a = 1 := by
    apply rational_unit (div_pos s.property.1 ha)
    intro q
    have heq : ‖(s.val.val : FieldAt q)‖ = ‖(a : FieldAt q)‖ := by
      rw [← at_val]
      by_cases hq : q ∈ S
      · exact (hs ⟨q, hq⟩).trans (hin ⟨q, hq⟩).symm
      · exact (s.property.2 q hq).trans (hout q hq).symm
    rw [Rat.cast_div, norm_div, heq, div_self (norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr ha.ne'))]
  exact Subtype.ext (Units.ext ((div_eq_one_iff_eq ha.ne').mp he))

section Local

variable {k : Type} [NontriviallyNormedField k] [CharZero k]

private lemma reflection_action (i : PGL2InvolutionStatement) :
    ∃ e : upstairs k ≃ₜ* upstairs k, Function.Involutive e ∧
      ∀ a : upstairs k, (e a).val = reflection k * a.val * (reflection k)⁻¹ := by
  let d := reflection k
  have hd : d⁻¹ = d := Units.ext rfl
  have form := (i k).2.2.1
  have hn (x : upstairs k) : d * x.val * d⁻¹ ∈ upstairs k := by
    obtain ⟨a, b, hx⟩ := (form _).mp x.property
    refine (form _).mpr ⟨a, -b, ?_⟩
    rw [hd, Units.val_mul, Units.val_mul, hx,
      show d.val = !![1, 0; 0, -1] from rfl]
    simp
  let f : upstairs k → upstairs k := fun x => ⟨_, hn x⟩
  have hf : Function.Involutive f := by
    intro x
    apply Subtype.ext
    change d⁻¹ * (d * x.val * d⁻¹) * d = x.val
    simp [mul_assoc]
  have hc : Continuous f := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  refine ⟨{ toFun := f, invFun := f, left_inv := hf, right_inv := hf,
            map_mul' := ?_, continuous_toFun := hc, continuous_invFun := hc }, hf, fun _ => rfl⟩
  intro x y
  apply Subtype.ext
  change d * (x.val * y.val) * d⁻¹ = (d * x.val * d⁻¹) * (d * y.val * d⁻¹)
  simp only [mul_assoc, inv_mul_cancel_left]

variable [ProperSpace k] {smooth : (GL2 k → ℝ) → Prop} (h : LocalGerm k smooth) (m : Measures k)

/-- Reflection acts on the same measured quotient as in the local germ. -/
private lemma local_row (i : PGL2InvolutionStatement) :
    (∀ c, row h m (-c) = row h m c) ∧ (∀ c, 0 ≤ row h m c) ∧
    (letI := borel kˣ; Integrable (row h m) m.dc) := by
  let A := Matrix (Fin 2) (Fin 2) k
  have : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → k))
  have : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → k))
  have : SecondCountableTopology Aᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : LocallyCompactSpace (GL2 k) := inferInstance
  have : SecondCountableTopology (GL2 k) := Units.isInducing_embedProduct.secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace A :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → k))
  have : TopologicalSpace.PseudoMetrizableSpace Aᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (GL2 k) :=
    Units.isInducing_embedProduct.pseudoMetrizableSpace
  have hc : IsClosed (upstairs k : Set (GL2 k)) := Set.isClosed_centralizer {M k}
  have : LocallyCompactSpace (upstairs k) := hc.locallyCompactSpace
  have : LocallyCompactSpace (Q k) := leftQuotient_locallyCompactSpace (upstairs k)
  have : SecondCountableTopology (Q k) :=
    (leftQuotient_isOpenQuotientMap (upstairs k)).secondCountableTopology
  let := borel kˣ
  let := borel (GL2 k)
  let := borel (upstairs k)
  let := borel (Q k)
  have : BorelSpace (GL2 k) := ⟨rfl⟩
  have : BorelSpace (upstairs k) := ⟨rfl⟩
  have : BorelSpace (Q k) := ⟨rfl⟩
  have := m.haar
  have := m.positive
  have := m.finite
  obtain ⟨_, _, hpos, _, _, _, _, _, _, hev, _, _⟩ :=
    (h m.dc m.ν).choose_spec.choose_spec.choose_spec
  obtain ⟨h0, hrep, hint, _⟩ := hev.self_of_nhds
  have he : nearby k 0 h0 = M k := Units.ext rfl
  simp only [orbit, he] at hrep hint
  refine ⟨?_, fun c => integral_nonneg (fun q => hpos _), hint.integral_prod_left⟩
  obtain ⟨dg, dt, hg, _, ht, htr, hν⟩ := m.quotient
  obtain ⟨e, hei, hea⟩ := reflection_action (k := k) i
  have : SigmaCompactSpace (upstairs k) := hc.sigmaCompactSpace
  have : TopologicalSpace.PseudoMetrizableSpace (upstairs k) :=
    IsInducing.subtypeVal.pseudoMetrizableSpace
  have hm := RankinSelberg.measurePreserving_involutive_automorphism e hei dt
  obtain ⟨E, hE, _, hpres⟩ := conjugateMeasure (GL2 k) (upstairs k) (upstairs k) hc
    (reflection k) e hea dg dt dt hm m.ν hν
  intro c
  unfold row
  refine Eq.trans ?_ ((hpres m.ν hν).integral_comp E.toMeasurableEquiv.measurableEmbedding _)
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    have hd : (reflection k)⁻¹ * M k * reflection k =
        GeneralLinearGroup.scalar (Fin 2) (-1) * M k := (i k).2.2.2.2.1
    have hsc := scalar_conjugate (-1) g⁻¹ (M k)
    rw [inv_inv] at hsc
    have hconj : (reflection k * g)⁻¹ * M k * (reflection k * g) =
        GeneralLinearGroup.scalar (Fin 2) (-1) * (g⁻¹ * M k * g) := by
      rw [← hsc, ← hd, _root_.mul_inv_rev]
      simp only [mul_assoc]
    rw [hE, hrep, hrep, hconj, ← mul_assoc (GeneralLinearGroup.scalar (Fin 2) c),
      ← map_mul, mul_neg_one]

omit [ProperSpace k] in
/-- Translate the unit shell using the very same scalar Haar measure. -/
private lemma unit_piece (r : ℚˣ) :
    letI := borel kˣ
    piece h m {c | ‖c.val‖ = 1} r =
      ∫ c in {c : kˣ | ‖(atField k r).val‖ = ‖c.val‖}, row h m c ∂m.dc := by
  let := borel kˣ
  have : BorelSpace kˣ := ⟨rfl⟩
  have := m.haar
  let a := atField k r
  have ht := (measurePreserving_mul_left m.dc a).setIntegral_preimage_emb
    (Homeomorph.mulLeft a).toMeasurableEquiv.measurableEmbedding (row h m)
    {c : kˣ | ‖a.val‖ = ‖c.val‖}
  have he : (fun x => a * x) ⁻¹' {c : kˣ | ‖a.val‖ = ‖c.val‖} = {c : kˣ | ‖c.val‖ = 1} := by
    ext x
    change ‖a.val‖ = ‖(a * x).val‖ ↔ ‖x.val‖ = 1
    rw [Units.val_mul, norm_mul, eq_comm, mul_eq_left₀ (norm_ne_zero_iff.mpr a.ne_zero)]
  rw [he] at ht
  simp_rw [mul_comm a] at ht
  exact ht

end Local

private lemma real_piece (h : LocalGerm ℝ RealSmooth) (m : Measures ℝ)
    (heven : ∀ c, row h m (-c) = row h m c) (hint : letI := borel ℝˣ; Integrable (row h m) m.dc)
    (r : ℚˣ) (hr : 0 < r.val) :
    piece h m {c | 0 < c.val} r = scalarIntegral h m / 2 := by
  let := borel ℝˣ
  have : BorelSpace ℝˣ := ⟨rfl⟩
  have := m.haar
  let U := {c : ℝˣ | 0 < c.val}
  have hu : MeasurableSet U := (isOpen_lt continuous_const Units.continuous_val).measurableSet
  have translate (a : ℝˣ) := (measurePreserving_mul_left m.dc a).setIntegral_preimage_emb
    (Homeomorph.mulLeft a).toMeasurableEquiv.measurableEmbedding (row h m) U
  have hneg : (fun x : ℝˣ => -1 * x) ⁻¹' U = Uᶜ := by
    ext x
    change 0 < (↑((-1 : ℝˣ) * x) : ℝ) ↔ ¬0 < x.val
    simp only [neg_one_mul, Units.val_neg, neg_pos, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left x.ne_zero)
  have hn := translate (-1)
  rw [hneg] at hn
  simp only [neg_one_mul, heven] at hn
  let a := atField ℝ r
  have ha : 0 < a.val := by
    unfold a
    rwa [at_val, Rat.cast_pos]
  have hpos : (fun x => a * x) ⁻¹' U = U := by
    ext x
    exact mul_pos_iff_of_pos_left ha
  have hp := translate a
  rw [hpos] at hp
  simp_rw [mul_comm a] at hp
  have ht := integral_add_compl hu hint
  change (∫ c in U, row h m (c * a) ∂m.dc) = (∫ c, row h m c ∂m.dc) / 2
  rw [hp, ← ht, hn]
  ring

/-- Sum disjoint measurable boxes by integrating the product of the local rows. -/
private lemma sum_boxes {ι R : Type} [Fintype ι] [Countable R] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (U : R → ∀ i, Set (E i)) (hm : ∀ r i, MeasurableSet (U r i))
    (hu : ∀ x : ∀ i, E i, ∃! r, ∀ i, x i ∈ U r i) :
    HasSum (fun r => ∏ i, ∫ x in U r i, f i x ∂μ i) (∏ i, ∫ x, f i x ∂μ i) := by
  let B (r : R) := Set.univ.pi (U r)
  have hB (r : R) : MeasurableSet (B r) := MeasurableSet.univ_pi (hm r)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro r s hrs
    exact Set.disjoint_left.mpr fun x hr hs => hrs
      ((hu x).unique (Set.mem_univ_pi.mp hr) (Set.mem_univ_pi.mp hs))
  have hall : (⋃ r, B r) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨r, hr, _⟩ := hu x
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_univ_pi.mpr hr⟩
  have ht := hasSum_integral_iUnion hB hd (Integrable.fintype_prod_dep hf).integrableOn
  rw [hall, setIntegral_univ, integral_fintype_prod_eq_prod] at ht
  simp only [B, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod] at ht
  exact ht

private lemma dc_sigma_finite {k : Type} [NontriviallyNormedField k] [ProperSpace k]
    (m : Measures k) : letI := borel kˣ; SigmaFinite m.dc := by
  let := borel kˣ
  have : BorelSpace kˣ := ⟨rfl⟩
  have : SecondCountableTopology kˣ := Units.isEmbedding_val₀.isInducing.secondCountableTopology
  have := m.haar
  infer_instance

private lemma finite_sum {S : Finset Primes} (h : PGL2GermStatement) (m : ProductMeasures S)
    (hint : ∀ p : ↥S, letI := borel (FieldAt p.val)ˣ
      Integrable (row (h.2 p.val.val).2 (m.padic p)) (m.padic p).dc) :
    HasSum (fun r : Lifts S => ∏ p : ↥S,
      piece (h.2 p.val.val).2 (m.padic p) {c | ‖c.val‖ = 1} r.val)
      (∏ p : ↥S, scalarIntegral (h.2 p.val.val).2 (m.padic p)) := by
  let X (p : ↥S) := (FieldAt p.val)ˣ
  let : ∀ p, MeasurableSpace (X p) := fun p => borel (X p)
  let μ : ∀ p, Measure (X p) := fun p => (m.padic p).dc
  have : ∀ p, SigmaFinite (μ p) := fun p => dc_sigma_finite (m.padic p)
  let f : ∀ p, X p → ℝ := fun p => row (h.2 p.val.val).2 (m.padic p)
  let U (r : Lifts S) (p : ↥S) : Set (X p) :=
    {c | ‖(atField (FieldAt p.val) r.val).val‖ = ‖c.val‖}
  have hm (r : Lifts S) (p : ↥S) : MeasurableSet (U r p) := by
    let := borel (FieldAt p.val)ˣ
    have : BorelSpace (FieldAt p.val)ˣ := ⟨rfl⟩
    exact (isClosed_eq continuous_const Units.continuous_val.norm).measurableSet
  have : Countable ℚˣ := Units.val_injective.countable
  have ht := sum_boxes (E := X) μ f hint U hm (norm_partition S)
  refine ht.congr_fun (fun r => ?_)
  exact Finset.prod_congr rfl fun p _ => unit_piece (h.2 p.val.val).2 (m.padic p) r.val

end PGL2Involution

open PGL2Involution

/-- Positive rational lifts partition the finite scalar coordinates. Only the real sign
contributes a factor of two to the unfolded product. -/
theorem pgl2Scalar : PGL2ScalarStatement := by
  intro i
  refine ⟨positive_lift i, sign_pair i, fun _ _ _ => scalar_centralizer,
    outside_level, norm_partition, ?_⟩
  intro h S m
  obtain ⟨he, hpos, hint⟩ := local_row h.1.2 m.real i
  have hp (p : ↥S) := local_row (h.2 p.val.val).2 (m.padic p) i
  refine ⟨he, fun p => (hp p).1, ?_, ?_⟩
  · intro r
    exact mul_nonneg (integral_nonneg fun c => hpos _)
      (Finset.prod_nonneg fun p _ => integral_nonneg fun c => (hp p).2.1 _)
  · have hf := finite_sum h m (fun p => (hp p).2.2)
    have hs : HasSum (fibreTerm h m) (unfolded h m / 2) := by
      unfold unfolded
      rw [← div_mul_eq_mul_div]
      refine (hf.mul_left _).congr_fun fun r => ?_
      unfold fibreTerm
      rw [real_piece _ _ he hint r.val r.property.1]
    exact ⟨hs, hs.tsum_eq⟩

end Langlands.Stabilization.Descent
