import Langlands.Analysis.LocalSobolevPointwise
import Langlands.Representation.RealReductive.UnitaryLieOrbitalDerivativeBound
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Removing a fixed inverse-gap bound on angle chambers

An inward direction separates the angles at a rate proportional to the
distance along the ray. A moving Taylor center then bounds all derivatives
when the same inverse-gap exponent is available for every order.
-/

open Filter Function Langlands.Analysis Set Topology
open scoped Classical ContDiff Nat

namespace Langlands.RealReductive

noncomputable section

section TaylorBound

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem inv_factorial_le_one (k : ℕ) : (k ! : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)

/-- In the derivative of the moving Taylor polynomial the factor
`(x - t) ^ m` cancels the growth `t⁻¹ ^ m` on `[x, 1]`. -/
private theorem norm_at_zero_le_of_iteratedDeriv_inverse_pow
    {f : ℝ → V} (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (h0 : ContinuousAt f 0)
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiffAt ℝ ∞ f t)
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) f t‖ ≤ C * t⁻¹ ^ m) :
    ‖f 0‖ ≤ (∑ k ∈ Finset.range (m + 1), ‖iteratedDeriv k f 1‖) + C := by
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ‖f x‖ ≤ (∑ k ∈ Finset.range (m + 1), ‖iteratedDeriv k f 1‖) + C := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx₁
    · have h1 := Finset.single_le_sum (f := fun k => ‖iteratedDeriv k f 1‖)
        (fun k _ => norm_nonneg _) (show 0 ∈ Finset.range (m + 1) by simp)
      exact (by simpa only [iteratedDeriv_zero] using h1 : ‖f 1‖ ≤ _).trans (le_add_of_nonneg_right hC)
    let s := Icc x 1
    have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hx₁
    have hd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f s := fun t ht =>
      ((hf t ⟨hx.1.trans_le ht.1, ht.2⟩).of_le (by exact_mod_cast le_top)).contDiffWithinAt
    have hd' : DifferentiableOn ℝ (iteratedDerivWithin m f s) s :=
      hd.differentiableOn_iteratedDerivWithin (by exact_mod_cast m.lt_succ_self) hs
    have hw (k : ℕ) (t : ℝ) (ht : t ∈ s) :
        iteratedDerivWithin k f s t = iteratedDeriv k f t :=
      iteratedDerivWithin_eq_iteratedDeriv hs
        ((hf t ⟨hx.1.trans_le ht.1, ht.2⟩).of_le (by exact_mod_cast le_top)) ht
    let P (t : ℝ) := taylorWithinEval f m s t x
    have hP (t : ℝ) (ht : t ∈ s) :
        HasDerivWithinAt P (((m ! : ℝ)⁻¹ * (x - t) ^ m) • iteratedDerivWithin (m + 1) f s t)
          s t :=
      hasDerivWithinAt_taylorWithinEval_at_Icc x hx₁ ht hd.of_succ hd'
    have hCoeff (t : ℝ) (ht : t ∈ Ico x 1) :
        ‖((m ! : ℝ)⁻¹ * (x - t) ^ m) • iteratedDerivWithin (m + 1) f s t‖ ≤ C := by
      have ht₀ := hx.1.trans_le ht.1
      have habs : |x - t| ≤ t := by rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]; linarith [hx.1]
      rw [hw _ _ ⟨ht.1, ht.2.le⟩, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ (m ! : ℝ)⁻¹)]
      calc
        _ ≤ (1 * t ^ m) * (C * t⁻¹ ^ m) :=
          mul_le_mul
            (mul_le_mul (inv_factorial_le_one _) (pow_le_pow_left₀ (abs_nonneg _) habs _)
              (pow_nonneg (abs_nonneg _) _) zero_le_one)
            (hbound t ⟨ht₀, ht.2.le⟩) (norm_nonneg _) (by positivity)
        _ = C := by
          rw [one_mul, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
    have hPdiff := norm_image_sub_le_of_norm_deriv_le_segment' hP hCoeff 1 ⟨hx₁.le, le_rfl⟩
    have hPx : P x = f x := taylorWithinEval_self f m s x
    have hP1 : ‖P 1‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖iteratedDeriv k f 1‖ := by
      change ‖taylorWithinEval f m s 1 x‖ ≤ _
      rw [taylor_within_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have habs : |x - 1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]
      rw [hw _ _ ⟨hx.2, le_rfl⟩, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)⁻¹)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      calc
        _ ≤ 1 * |x - 1| ^ k :=
          mul_le_mul_of_nonneg_right (inv_factorial_le_one _) (pow_nonneg (abs_nonneg _) _)
        _ ≤ _ := by simpa only [one_mul] using pow_le_one₀ (abs_nonneg _) habs (n := k)
    calc
      ‖f x‖ = ‖(f x - P 1) + P 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - P 1‖ + ‖P 1‖ := norm_add_le _ _
      _ ≤ C * (1 - x) + (∑ k ∈ Finset.range (m + 1), ‖iteratedDeriv k f 1‖) := by
        rw [norm_sub_rev, ← hPx]
        exact add_le_add hPdiff hP1
      _ ≤ _ := by linarith [mul_nonneg hC hx.1.le]
  exact le_of_tendsto (h0.norm.tendsto.mono_left nhdsWithin_le_nhds) hnear

private theorem norm_iteratedDeriv_affine_le {f : E → V} (x v : E) (t : ℝ) (k : ℕ)
    (hf : ContDiffAt ℝ ∞ f (x + t • v)) :
    ‖iteratedDeriv k (fun u : ℝ => f (x + u • v)) t‖ ≤
      ‖iteratedFDeriv ℝ k f (x + t • v)‖ * ‖v‖ ^ k := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v
  let g : E → V := fun y => f (x + y)
  have hg : ContDiffAt ℝ (k : ℕ∞ω) g (L t) :=
    (hf.of_le (by exact_mod_cast le_top)).comp (L t) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨s, hs, hgs⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨u, hus, huo, hLt⟩ := mem_nhds_iff.mp hs
  have hopen := huo.preimage L.continuous
  have hchain := L.iteratedFDerivWithin_comp_right (hgs.mono hus) huo.uniqueDiffOn
    hopen.uniqueDiffOn hLt (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hopen hLt, iteratedFDerivWithin_of_isOpen k huo hLt] at hchain
  calc
    _ = ‖iteratedFDeriv ℝ k (g ∘ L) t‖ := (norm_iteratedFDeriv_eq_norm_iteratedDeriv).symm
    _ ≤ ‖iteratedFDeriv ℝ k g (L t)‖ * ‖L‖ ^ k := by
      rw [hchain]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ k g (L t)).norm_compContinuousLinearMap_le (fun _ => L)
    _ = _ := by
      rw [show g = (fun y => f (x + y)) from rfl, iteratedFDeriv_comp_add_left,
        ContinuousLinearMap.norm_toSpanSingleton]
      rfl

end TaylorBound

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n

/-- In an ordered angle chamber, the coordinates of each factor are
strictly increasing in the order specified by its permutation. -/
def unitaryLieAngleChamber (w : ι → Equiv.Perm (Fin n)) : Set Angles :=
  {θ | ∀ i, StrictMono fun k : Fin n => θ (i, w i k)}

omit [Fintype ι] in
theorem exists_unitaryLieAngleChamber_of_separation {θ : Angles} {δ : ℝ}
    (hδ : 0 < δ) (hsep : HasUnitaryLieAngleSeparation δ θ) :
    ∃ w, θ ∈ unitaryLieAngleChamber w := by
  refine ⟨fun i => Tuple.sort fun k => θ (i, k), ?_⟩
  intro i
  apply (Tuple.monotone_sort (fun k => θ (i, k))).strictMono_of_injective
  apply Injective.comp _ (Equiv.injective _)
  intro k l he
  by_contra hn
  change θ (i, k) = θ (i, l) at he
  have hg := hsep i k l hn
  rw [he, sub_self, abs_zero] at hg
  exact (not_le_of_gt hδ) hg

private theorem exists_separation_of_mem_unitaryLieAngleChamber
    {w : ι → Equiv.Perm (Fin n)} {θ : Angles} (hθ : θ ∈ unitaryLieAngleChamber w) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, HasUnitaryLieAngleSeparation δ θ := by
  have hsep : ∀ᶠ δ in 𝓝 (0 : ℝ), HasUnitaryLieAngleSeparation δ θ := by
    unfold HasUnitaryLieAngleSeparation
    simp only [eventually_all]
    intro i k l hkl
    have hinj : Injective fun k => θ (i, k) := by
      intro a b hab
      have he : θ (i, w i ((w i).symm a)) = θ (i, w i ((w i).symm b)) := by simpa using hab
      exact (w i).symm.injective ((hθ i).injective he)
    have hp : 0 < |θ (i, k) - θ (i, l)| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => hkl (hinj h)))
    exact (continuousAt_id.eventually_lt_const hp).mono (fun _ h => h.le)
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨δ, hδ, hgap⟩ := (hnear.and (hsep.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ, hδ, hgap⟩

private theorem unitaryLieAngleChamber_ray {w : ι → Equiv.Perm (Fin n)}
    {θ : Angles} (hθ : θ ∈ unitaryLieAngleChamber w) :
    ∃ v : Angles, ‖v‖ ≤ n ∧
      ∀ t : ℝ, 0 ≤ t → HasUnitaryLieAngleSeparation t (θ + t • v) := by
  let v : Angles := fun ik => ((w ik.1).symm ik.2 : ℕ)
  have hv : ‖v‖ ≤ (n : ℝ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ik => by
    simp only [v, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast ((w ik.1).symm ik.2).isLt.le
  refine ⟨v, hv, fun t ht i k l hkl => ?_⟩
  have hforward (a b : Fin n) (hab : a < b) :
      t ≤ (θ + t • v) (i, w i b) - (θ + t • v) (i, w i a) := by
    change t ≤ (θ (i, w i b) + t * (((w i).symm (w i b) : Fin n) : ℕ)) -
      (θ (i, w i a) + t * (((w i).symm (w i a) : Fin n) : ℕ))
    simp only [Equiv.symm_apply_apply]
    have hab₁ : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    have ht' := mul_le_mul_of_nonneg_left hab₁ ht
    linarith [(hθ i hab).le, ht']
  have hne : (w i).symm k ≠ (w i).symm l := fun he => hkl ((w i).symm.injective he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_sub_comm]
    exact (by simpa using hforward _ _ hlt : t ≤ (θ + t • v) (i, l) - (θ + t • v) (i, k)).trans
      (le_abs_self _)
  · exact (by simpa using hforward _ _ hgt : t ≤ (θ + t • v) (i, k) - (θ + t • v) (i, l)).trans
      (le_abs_self _)

set_option maxHeartbeats 600000 in
/-- A fixed inverse-gap exponent valid at every derivative order gives
uniform bounds up to the walls, with one constant for all chambers. -/
theorem exists_iteratedFDeriv_bound_of_unitaryLieAngleDerivativeBounds
    {Φ : Angles → ℂ} {r : ℝ} {N : ℕ}
    (h : ∀ k, HasUnitaryLieAngleDerivativeBound Φ (r + n) k N) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : ι → Equiv.Perm (Fin n)) (θ : Angles),
      θ ∈ unitaryLieAngleChamber w → ‖θ‖ ≤ r → ‖iteratedFDeriv ℝ j Φ θ‖ ≤ B := by
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice h
  let A (k : ℕ) := C (k + j) * (n : ℝ) ^ k
  have hA (k : ℕ) : 0 ≤ A k := mul_nonneg (hC _).1 (pow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨(∑ k ∈ Finset.range (N + 1), A k) + A (N + 1),
    add_nonneg (Finset.sum_nonneg fun k _ => hA k) (hA _), ?_⟩
  intro w θ hθ hθr
  obtain ⟨v, hv, hray⟩ := unitaryLieAngleChamber_ray hθ
  let γ (t : ℝ) := θ + t • v
  let f (t : ℝ) := iteratedFDeriv ℝ j Φ (γ t)
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖γ t‖ ≤ r + n := by
    calc
      _ ≤ ‖θ‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hθr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv)
  have hφ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ContDiffAt ℝ ∞ Φ (γ t) :=
    ((hC 0).2 t (γ t) ht.1 ht.2 (hγ t ⟨ht.1.le, ht.2⟩) (hray t ht.1.le)).1
  have hγsmooth (t : ℝ) : ContDiffAt ℝ ∞ γ t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hf (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ContDiffAt ℝ ∞ f t :=
    ((hφ t ht).iteratedFDeriv_right (by simp)).comp t (hγsmooth t)
  obtain ⟨δ, hδ, hgap⟩ := exists_separation_of_mem_unitaryLieAngleChamber hθ
  have hφ₀ : ContDiffAt ℝ ∞ Φ θ :=
    ((hC 0).2 δ θ hδ.1 hδ.2 (hθr.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hgap).1
  have h0 : ContinuousAt f 0 := by
    have he : γ 0 = θ := by simp [γ]
    have hΦ₀ : ContDiffAt ℝ ∞ Φ (γ 0) := he.symm ▸ hφ₀
    exact (hΦ₀.iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (i := j) (by simp)).continuousAt.comp
      (hγsmooth 0).continuousAt
  have hfbound (k : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖iteratedDeriv k f t‖ ≤ A k * t⁻¹ ^ N := by
    have hjet := norm_iteratedDeriv_affine_le θ v t k
      ((hφ t ht).iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (i := j) (by simp))
    change ‖iteratedDeriv k f t‖ ≤ _ at hjet
    rw [norm_iteratedFDeriv_iteratedFDeriv] at hjet
    refine hjet.trans ?_
    calc
      _ ≤ (C (k + j) * t⁻¹ ^ N) * (n : ℝ) ^ k :=
        mul_le_mul ((hC (k + j)).2 t (γ t) ht.1 ht.2 (hγ t ⟨ht.1.le, ht.2⟩) (hray t ht.1.le)).2
          (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity)
          (mul_nonneg (hC (k + j)).1 (pow_nonneg (inv_nonneg.mpr ht.1.le) _))
      _ = _ := by dsimp [A]; ring
  have hzero := norm_at_zero_le_of_iteratedDeriv_inverse_pow N (hA (N + 1)) h0 hf
    (hfbound (N + 1))
  have hsum : (∑ k ∈ Finset.range (N + 1), ‖iteratedDeriv k f 1‖) ≤
      ∑ k ∈ Finset.range (N + 1), A k := by
    apply Finset.sum_le_sum
    intro k _
    simpa using hfbound k 1 ⟨zero_lt_one, le_rfl⟩
  calc
    _ = ‖f 0‖ := by simp [f, γ]
    _ ≤ _ := hzero.trans (add_le_add hsum le_rfl)

end

end Langlands.RealReductive
