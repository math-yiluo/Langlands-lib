import Langlands.Stabilization.Local.ShiftedCoefficient
import Langlands.Stabilization.Local.SpectralMeasureProof
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Finite differences for shifted coefficients

The Fourier coefficients of a function with binomial denominator on a shifted
contour satisfy a first-order recurrence in each factor. Together with the
geometric decay of the coefficients along a ray, it shows that the coefficients
do not depend on the admissible shift and that their support is finite in every
upper half-space of the direction. -/

noncomputable section
open Classical Complex MeasureTheory Filter Topology

namespace Langlands.Stabilization.Local.Spectral

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
variable {w ν ν' : V →ₗ[ℝ] ℝ} {f g : Torus Λ → ℂ} {L : List (↥Λ × ℂ)}

private theorem mono_add (x y : Λ) (z : Torus Λ) :
    monomial (x + y) z = monomial x z * monomial y z := by
  rcases z with ⟨_,l,rfl⟩
  exact (congrArg exp (map_add l (x : V) y)).trans (exp_add _ _)

private theorem mono_zero (z : Torus Λ) : monomial 0 z = 1 := by
  rcases z with ⟨_,l,rfl⟩
  change exp (l 0) = 1
  rw [map_zero, exp_zero]

private theorem mono_inv (x : Λ) (z : Torus Λ) : monomial (-x) z * monomial x z = 1 := by
  rw [← mono_add, neg_add_cancel, mono_zero]

private theorem mono_ne (x : Λ) (z : Torus Λ) : monomial x z ≠ 0 := by
  rcases z with ⟨_,l,rfl⟩
  exact exp_ne_zero _

/-- On the contour shifted by `ν`, a lattice monomial is `exp (ν x)` times the phase. -/
theorem contour_monomial (ν : V →ₗ[ℝ] ℝ) (x : Λ) (t : RealTorus Λ) :
    monomial x (contour ν t) = exp (ν x) * phase x t := by
  change exp ((ν x : ℝ) + I * (t.out x : ℝ)) = _
  rw [mul_comm I, exp_add]
  rfl

/-- The absolute value of a lattice monomial on the contour shifted by `ν`. -/
theorem contour_norm (ν : V →ₗ[ℝ] ℝ) (x : Λ) (t : RealTorus Λ) :
    ‖monomial x (contour ν t)‖ = Real.exp (ν x) := by
  change ‖exp ((ν x : ℝ) + I * (t.out x : ℝ))‖ = _
  simp [Complex.norm_exp]

private theorem mono_cont (ν : V →ₗ[ℝ] ℝ) (x : Λ) :
    Continuous (fun t => monomial x (contour ν t)) := by
  simp only [contour_monomial]
  exact continuous_const.mul (phase_continuous x)

private theorem regular_span (hf : f ∈ regular Λ) :
    f ∈ Submodule.span ℂ (Set.range (monomial (Λ := Λ))) := by
  change f ∈ (Algebra.adjoin ℂ (Set.range (monomial (Λ := Λ)))).toSubmodule at hf
  rw [Algebra.adjoin_eq_span] at hf
  refine Submodule.span_mono ?_ hf
  intro m hm
  induction hm using Submonoid.closure_induction with
  | mem m hm => exact hm
  | one => exact ⟨0, funext mono_zero⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x + y, funext (mono_add x y)⟩

private theorem regular_cont (ν : V →ₗ[ℝ] ℝ) (hf : f ∈ regular Λ) :
    Continuous (fun t => f (contour ν t)) := by
  have hs := regular_span hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem f hf => obtain ⟨x,rfl⟩ := hf; exact mono_cont ν x
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

private theorem denom_cont (ν : V →ₗ[ℝ] ℝ) (L : List (↥Λ × ℂ)) :
    Continuous (fun t => denominator L (contour ν t)) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih => exact ((mono_cont ν p.1).sub continuous_const).mul ih

/-- An admissible shift avoids every zero of the denominator. -/
theorem DeepShift.nonzero (h : DeepShift w ν L) (t : RealTorus Λ) :
    denominator L (contour ν t) ≠ 0 := by
  induction L with
  | nil => exact one_ne_zero
  | cons p L ih =>
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    intro he
    have hn := congrArg norm he
    rw [contour_norm] at hn
    rcases h p List.mem_cons_self with h0|hp|hn'
    · exact mono_ne _ _ (he.trans h0)
    · exact hp.2.ne hn.symm
    · exact hn'.2.ne hn

variable (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]

/-- The coefficients of a lattice monomial on any contour, by character orthogonality. -/
theorem shifted_monomial (h : FullLattice Λ) (ν : V →ₗ[ℝ] ℝ) (x y : Λ) :
    shifted σ ν (monomial y) x = if y = x then 1 else 0 := by
  unfold shifted
  simp only [← mono_add, ← sub_eq_add_neg]
  simp only [contour_monomial, integral_const_mul, integral_phase h]
  by_cases he : y = x
  · subst y; simp
  · simp [sub_eq_zero, he]

omit [IsProbabilityMeasure σ] in
private theorem shifted_int [CompactSpace (RealTorus Λ)] (x : Λ)
    (hf : Continuous (fun t => f (contour ν t))) :
    Integrable (fun t => f (contour ν t) * monomial (-x) (contour ν t)) σ :=
  (hf.mul (mono_cont ν (-x))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem regular_controlled (h : FullLattice Λ) (hf : f ∈ regular Λ) :
    Controlled σ w ν ν' f := by
  have := h.compact
  have hs := regular_span hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨y,rfl⟩ := hf
    refine ⟨funext fun x => by rw [shifted_monomial σ h, shifted_monomial σ h], fun b => ?_⟩
    apply (Set.finite_singleton y).subset
    rintro x ⟨_,hx⟩
    by_contra he
    exact hx (by rw [shifted_monomial σ h, ite_eq_right (Ne.symm he)])
  | zero =>
    have hz (v : V →ₗ[ℝ] ℝ) (x : Λ) : shifted σ v 0 x = 0 := by simp [shifted]
    exact ⟨funext fun x => (hz ν x).trans (hz ν' x).symm, fun b => by simp [hz]⟩
  | add f g hf hg ih ig =>
    have hr {F : Torus Λ → ℂ} (he : F ∈ Submodule.span ℂ (Set.range (monomial (Λ := Λ)))) :
        F ∈ regular Λ := Algebra.span_le_adjoin ℂ _ he
    have ha (v : V →ₗ[ℝ] ℝ) (x : Λ) :
        shifted σ v (f+g) x = shifted σ v f x + shifted σ v g x := by
      simp only [shifted, Pi.add_apply, add_mul]
      exact integral_add (shifted_int σ x (regular_cont v (hr hf)))
        (shifted_int σ x (regular_cont v (hr hg)))
    refine ⟨funext fun x => by rw [ha, ha, ih.1, ig.1], fun b => ?_⟩
    apply ((ih.2 b).union (ig.2 b)).subset
    rintro x ⟨hb,hx⟩
    by_cases he : shifted σ ν f x = 0
    · exact Or.inr ⟨hb, fun hg => hx (by rw [ha, he, hg, add_zero])⟩
    · exact Or.inl ⟨hb,he⟩
  | smul c f _ ih =>
    have he (v : V →ₗ[ℝ] ℝ) (x : Λ) : shifted σ v (c • f) x = c * shifted σ v f x := by
      simp only [shifted, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    refine ⟨funext fun x => by rw [he, he, ih.1], fun b => ?_⟩
    exact (ih.2 b).subset fun x hx => ⟨hx.1,fun hz => hx.2 (by rw [he, hz, mul_zero])⟩

section Recurrence

variable [CompactSpace (RealTorus Λ)] {a : Λ} {c : ℂ}

private def timesFactor (a : Λ) (c : ℂ) (f : Torus Λ → ℂ) (z : Torus Λ) : ℂ :=
  f z * (monomial a z - c)

omit [IsProbabilityMeasure σ] in
private theorem recurrence (hf : Continuous (fun t => f (contour ν t))) (a x : Λ) (c : ℂ) :
    shifted σ ν (timesFactor a c f) (x+a) =
      shifted σ ν f x - c * shifted σ ν f (x+a) := by
  have e (t : RealTorus Λ) : timesFactor a c f (contour ν t) *
      monomial (-(x+a)) (contour ν t) =
      f (contour ν t) * monomial (-x) (contour ν t) -
      c * (f (contour ν t) * monomial (-(x+a)) (contour ν t)) := by
    unfold timesFactor
    rw [mul_sub, sub_mul, mul_assoc, ← mono_add, show a + -(x + a) = -x by abel]
    ring
  simp only [shifted, e]
  rw [integral_sub (shifted_int σ x hf) ((shifted_int σ (x+a) hf).const_mul c),
    integral_const_mul]

omit [σ.IsAddHaarMeasure] in
private theorem tail_zero (hf : Continuous (fun t => f (contour ν t)))
    (hc : ‖c‖ < Real.exp (ν a)) (x : Λ) :
    Tendsto (fun n : ℕ => c^n * shifted σ ν f (x+n•a)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (y : Λ) : ‖shifted σ ν f y‖ ≤ C * Real.exp (-ν y) := by
    have hpt (t : RealTorus Λ) :
        ‖f (contour ν t) * monomial (-y) (contour ν t)‖ ≤ C * Real.exp (-ν y) := by
      rw [norm_mul, contour_norm, AddSubgroup.coe_neg, map_neg]
      exact mul_le_mul_of_nonneg_right (hC t trivial) (Real.exp_pos _).le
    simpa [shifted] using
      (norm_integral_le_of_norm_le_const (μ := σ) (Eventually.of_forall hpt))
  let r := ‖c‖ / Real.exp (ν a)
  have hr : r < 1 := (div_lt_one (Real.exp_pos _)).mpr hc
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hn (n : ℕ) : ‖c^n * shifted σ ν f (x+n•a)‖ ≤ r^n * (C * Real.exp (-ν x)) := by
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hb _) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, map_add, map_nsmul, neg_add,
      Real.exp_add, Real.exp_neg (n • ν a), Real.exp_nsmul]
    dsimp only [r]
    rw [div_pow, div_eq_mul_inv]
    ring
  exact squeeze_zero_norm hn (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const (C * Real.exp (-ν x)))

omit [CompactSpace (RealTorus Λ)] [Module ℝ V] in
private theorem recurrence_zero {F : Λ → ℂ} {x : Λ}
    (ht : Tendsto (fun n : ℕ => c^n * F (x+n•a)) atTop (𝓝 0))
    (he : ∀ n : ℕ, F (x+n•a) = c * F (x+n•a+a)) : F x = 0 := by
  have eq (n : ℕ) : c^n * F (x+n•a) = F x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, succ_nsmul, ← add_assoc, mul_assoc, ← he n, ih]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (eq n).symm)) ht

omit [CompactSpace (RealTorus Λ)] in
private theorem ray_finite {G : Λ → ℂ} {b : ℝ}
    (hG : {y : Λ | b ≤ w y ∧ G y ≠ 0}.Finite) (ha : 0 < w a) :
    {x : Λ | b ≤ w x ∧ ∃ n : ℕ, G (x+n•a) ≠ 0}.Finite := by
  let S := fun y : Λ => {x : Λ | b ≤ w x ∧ ∃ n : ℕ, y = x+n•a}
  have hs (y : Λ) : (S y).Finite := by
    obtain ⟨N,hN⟩ := exists_nat_gt ((w y - b) / w a)
    refine ((Set.finite_Iio N).image (fun n : ℕ => y - n•a)).subset ?_
    rintro x ⟨hx,n,rfl⟩
    refine ⟨n, ?_, add_sub_cancel_right _ _⟩
    have hn : (n : ℝ) ≤ (w (x + n•a : Λ) - b) / w a := by
      rw [le_div_iff₀ ha, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, map_add, map_nsmul,
        nsmul_eq_mul]
      linarith
    exact_mod_cast hn.trans_lt hN
  refine (hG.biUnion (t := S) (fun y _ => hs y)).subset ?_
  rintro x ⟨hx,n,hn⟩
  refine Set.mem_biUnion ⟨?_,hn⟩ ⟨hx,n,rfl⟩
  rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, map_add, map_nsmul]
  exact hx.trans (le_add_of_nonneg_right (nsmul_nonneg ha.le n))

private theorem controlled_of_factor
    (hf : Continuous (fun t => f (contour ν t))) (hf' : Continuous (fun t => f (contour ν' t)))
    (ha : 0 < w a) (hc : ‖c‖ < Real.exp (ν a)) (hc' : ‖c‖ < Real.exp (ν' a))
    (hg : Controlled σ w ν ν' (timesFactor a c f)) : Controlled σ w ν ν' f := by
  constructor
  · funext x
    apply sub_eq_zero.mp
    refine recurrence_zero (F := fun y => shifted σ ν f y - shifted σ ν' f y)
      (x := x) (a := a) (c := c) ?_ ?_
    · simpa only [mul_sub, sub_zero] using
        (tail_zero σ hf hc x).sub (tail_zero σ hf' hc' x)
    · intro n
      have he := congrFun hg.1 (x+n•a+a)
      rw [recurrence σ hf, recurrence σ hf'] at he
      rw [mul_sub]
      rw [sub_eq_iff_eq_add.mp he]
      ring
  · intro b
    refine (ray_finite (hg.2 b) ha).subset ?_
    rintro x ⟨hx,hn⟩
    refine ⟨hx, ?_⟩
    by_contra! hz
    apply hn
    refine recurrence_zero (tail_zero σ hf hc x) ?_
    intro n
    have he := hz (n+1)
    rw [succ_nsmul, ← add_assoc, recurrence σ hf] at he
    exact sub_eq_zero.mp he

end Recurrence

private def Matches (ν : V →ₗ[ℝ] ℝ) (L : List (↥Λ × ℂ)) (f g : Torus Λ → ℂ) : Prop :=
  ∀ t : RealTorus Λ, f (contour ν t) * denominator L (contour ν t) = g (contour ν t)

private theorem Matches.continuous (hm : Matches ν L f g) (hg : g ∈ regular Λ)
    (hd : DeepShift w ν L) : Continuous (fun t => f (contour ν t)) := by
  have he (t : RealTorus Λ) : f (contour ν t) =
      g (contour ν t) / denominator L (contour ν t) := (eq_div_iff (hd.nonzero t)).mpr (hm t)
  simp only [he]
  exact (regular_cont ν hg).div (denom_cont ν L) hd.nonzero

variable {a : Λ} {c : ℂ}

private theorem Matches.forward (hm : Matches ν ((a,c)::L) f g) :
    Matches ν L (timesFactor a c f) g := by
  intro t
  rw [timesFactor, mul_assoc]
  exact hm t

private theorem Matches.unit (hm : Matches ν ((a,0)::L) f g) :
    Matches ν L f (monomial (-a) * g) := by
  intro t
  rw [Pi.mul_apply, ← hm t]
  change _ = _ * (_ * ((monomial a (contour ν t) - 0) * denominator L (contour ν t)))
  rw [sub_zero, mul_left_comm, ← mul_assoc (monomial (-a) _), mono_inv, one_mul]

private theorem Matches.reverse (hm : Matches ν ((a,c)::L) f g) (hc : c ≠ 0) :
    Matches ν L (timesFactor (-a) c⁻¹ f) ((-c⁻¹) • (monomial (-a) * g)) := by
  intro t
  let z := contour ν t
  have he : monomial (-a) z - c⁻¹ = -c⁻¹ * (monomial (-a) z * (monomial a z - c)) := by
    rw [mul_sub, mono_inv]
    field_simp
    ring
  rw [timesFactor, he, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← hm t]
  change _ = -c⁻¹ * (monomial (-a) z * (f z * ((monomial a z - c) * denominator L z)))
  dsimp only [z]
  ring

private theorem reverse_norm (hc : Real.exp (ν a) < ‖c‖) :
    ‖c⁻¹‖ < Real.exp (ν (-a : Λ)) := by
  rw [norm_inv, AddSubgroup.coe_neg, map_neg, Real.exp_neg]
  simpa only [one_div] using one_div_lt_one_div_of_lt (Real.exp_pos _) hc

private theorem controlled_matches (h : FullLattice Λ)
    (hd : DeepShift w ν L) (hd' : DeepShift w ν' L) (hg : g ∈ regular Λ)
    (hm : Matches ν L f g) (hm' : Matches ν' L f g) : Controlled σ w ν ν' f := by
  have := h.compact
  induction L generalizing f g with
  | nil =>
    have he {v : V →ₗ[ℝ] ℝ} (hmv : Matches v [] f g) :
        shifted σ v f = shifted σ v g := by
      funext x
      have hfg (t : RealTorus Λ) : f (contour v t) = g (contour v t) := by
        simpa [denominator] using hmv t
      simp only [shifted, hfg]
    unfold Controlled
    rw [he hm, he hm']
    exact regular_controlled σ h hg
  | cons p L ih =>
    obtain ⟨a,c⟩ := p
    have hdL : DeepShift w ν L := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    have hdL' : DeepShift w ν' L := fun p hp => hd' p (List.mem_cons_of_mem _ hp)
    have hmreg : monomial (-a) ∈ regular Λ := Algebra.subset_adjoin ⟨-a,rfl⟩
    have hg' := (regular Λ).mul_mem hmreg hg
    by_cases hc : c = 0
    · subst c
      exact ih hdL hdL' hg' hm.unit hm'.unit
    have hf := hm.continuous hg hd
    have hf' := hm'.continuous hg hd'
    have hh := (hd (a,c) List.mem_cons_self).resolve_left hc
    have hh' := (hd' (a,c) List.mem_cons_self).resolve_left hc
    rcases hh with hp|hn
    · have hp' := hh'.resolve_right (fun hn => hp.1.not_gt hn.1)
      exact controlled_of_factor σ hf hf' hp.1 hp.2 hp'.2
        (ih hdL hdL' hg hm.forward hm'.forward)
    · have hn' := hh'.resolve_left (fun hp => hn.1.not_gt hp.1)
      have ha : 0 < w (-a : Λ) := by
        rw [AddSubgroup.coe_neg, map_neg]
        exact neg_pos.mpr hn.1
      exact controlled_of_factor σ hf hf' ha (reverse_norm hn.2) (reverse_norm hn'.2)
        (ih hdL hdL' ((regular Λ).smul_mem hg' (-c⁻¹)) (hm.reverse hc) (hm'.reverse hc))

omit [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] in
private theorem affine_identity (φ : AffineTorus Λ → ℂ) (x y : Λ) (ν : V →ₗ[ℝ] ℝ) :
    (∫ t, coefficient φ x (contour ν t) ∂σ) = shifted σ ν (coefficient φ y) (x-y) := by
  unfold shifted
  have he (z : Torus Λ) :
      coefficient φ x z = coefficient φ y z * monomial (-(x-y)) z := by
    have hneg : monomial (-x) z = (monomial x z)⁻¹ :=
      eq_inv_of_mul_eq_one_left (mono_inv x z)
    rw [neg_sub, sub_eq_add_neg, mono_add, hneg]
    simp only [coefficient, stripped, Units.val_one, one_mul]
    field_simp [mono_ne]
  simp only [he]

/-- Independence of the admissible shift and finiteness of support in upper
half-spaces, for binomial denominators and for affine functions. -/
theorem shiftedCoefficient : ShiftedCoefficientStatement.{u} := by
  intro V _ _ Λ h σ _ _ w ν ν' L hd hd'
  have hc (f g : Torus Λ → ℂ) (hg : g ∈ regular Λ)
      (hm : ∀ z, denominator L z ≠ 0 → f z * denominator L z = g z) :
      Controlled σ w ν ν' f :=
    controlled_matches σ h hd hd' hg (fun t => hm _ (hd.nonzero t))
      (fun t => hm _ (hd'.nonzero t))
  refine ⟨hd.nonzero, hc, ?_⟩
  rintro φ y ⟨_,_,_,g,hg,hm⟩
  have he := hc _ _ hg hm
  refine ⟨funext fun x => ?_, fun b => ?_⟩
  · exact (affine_identity σ φ x y ν).trans
      ((congrFun he.1 (x-y)).trans (affine_identity σ φ x y ν').symm)
  · refine ((he.2 (b - w y)).image (fun z => z + y)).subset ?_
    rintro x ⟨hb,hx⟩
    refine ⟨x-y, ⟨?_,?_⟩, sub_add_cancel _ _⟩
    · rw [AddSubgroup.coe_sub, map_sub]
      exact sub_le_sub hb le_rfl
    · exact fun hz => hx ((affine_identity σ φ x y ν).trans hz)

end Langlands.Stabilization.Local.Spectral
