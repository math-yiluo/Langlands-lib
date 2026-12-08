import Langlands.Analysis.SmoothIteratedFDerivSymm
import Langlands.Representation.RealReductive.UnitaryBlockPolynomialCancellation
import Langlands.Representation.RealReductive.UnitaryCollisionPolynomialCancellation

/-!
# Smooth invariant multipliers and the collision derivative

At zero the positive-root derivative of the product with an invariant
multiplier keeps only the top derivative of the other factor. Near zero the
same identity holds up to an error controlled by its lower derivatives.
The roots may be those of any torus reference spectrum, with the angles
translated to zero.
-/

open Filter MvPolynomial Set
open scoped BigOperators ContDiff Topology

namespace Langlands.RealReductive

noncomputable section

private theorem norm_iteratedFDeriv_mul_le_at {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a f : E → ℂ} {x : E} (ha : ContDiffAt ℝ ∞ a x)
    (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => a y * f y) x‖ ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j a x‖ * ‖iteratedFDeriv ℝ (m - j) f x‖ := by
  obtain ⟨s, hs, has⟩ := ha.contDiffOn (m := (m : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, ht, hft⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_mul_le (has.mono (hu.trans Set.inter_subset_left))
    (hft.mono (hu.trans Set.inter_subset_right)) huo.uniqueDiffOn hxu (n := m) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ huo hxu] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {θ₀ : TorusAngles ι n}

local notation "Angles" => TorusAngles ι n
local notation "m" => Finset.card (collisionRoots ι n θ₀)
local notation "D" => collisionDerivative ι n θ₀

omit [DecidableEq ι] in
private theorem contDiff_diagonalMultilinear {j : ℕ} (T : Angles [×j]→L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun θ : Angles => T (fun _ => θ)) :=
  T.contDiff.comp (ContinuousLinearMap.pi fun _ : Fin j =>
    ContinuousLinearMap.id ℝ Angles).contDiff

set_option maxHeartbeats 600000 in
private theorem collisionDerivative_mul_diagonalMultilinear_eq_zero
    {a : Angles → ℂ} (ha : ContDiff ℝ ∞ a)
    (haW : ∀ w : UnitaryWeylGroup ι n, (∀ i k, circlePoint (θ₀ (i, w i k)) =
      circlePoint (θ₀ (i, k))) → ∀ θ, a (permuteUnitaryAngles w θ) = a θ)
    {j : ℕ} (hj : j < m) (T : Angles [×j]→L[ℝ] ℂ) :
    D (fun θ => a θ * T (fun _ => θ)) 0 = 0 := by
  let P (r : Fin j → ι × Fin n) : MvPolynomial (ι × Fin n) ℝ := ∏ k, X (r k)
  let c (r : Fin j → ι × Fin n) : ℂ := T (fun k => Pi.single (r k) 1)
  let aP (r : Fin j → ι × Fin n) (θ : Angles) : ℂ :=
    a θ * (eval θ (P r) : ℝ)
  have hP (r : Fin j → ι × Fin n) : (P r).totalDegree ≤ j := by
    simpa [P, totalDegree_X] using totalDegree_finsetProd Finset.univ
      (fun k : Fin j => (X (r k) : MvPolynomial (ι × Fin n) ℝ))
  have hcancel (r : Fin j → ι × Fin n) : D (aP r) 0 = 0 :=
    collisionDerivative_mul_polynomial_eq_zero_of_totalDegree_lt θ₀ ha haW (P := P r)
      ((hP r).trans_lt hj)
  have haP (r : Fin j → ι × Fin n) : ContDiff ℝ ∞ (aP r) := by
    have hprod : ContDiff ℝ ∞ (fun θ : Angles => ∏ k : Fin j, θ (r k)) :=
      contDiff_prod (t := Finset.univ) fun k _ => contDiff_apply ℝ _ _
    simpa only [aP, P, map_prod, eval_X, Function.comp_apply, Complex.ofRealCLM_apply] using
      ha.mul (Complex.ofRealCLM.contDiff.comp hprod)
  have hdecomp : (fun θ => a θ * T (fun _ => θ)) = fun θ => ∑ r, c r * aP r θ := by
    funext θ
    have hθ : (∑ q : ι × Fin n, θ q • (Pi.single q 1 : Angles)) = θ := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    have hT : T (fun _ => θ) =
        ∑ r : Fin j → ι × Fin n, (∏ k, θ (r k)) • c r := by
      nth_rw 1 [← hθ]
      change T.toMultilinearMap (fun _ => ∑ q, θ q • (Pi.single q 1 : Angles)) = _
      rw [T.toMultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun r _ => T.map_smul_univ _ _
    rw [hT, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [aP, P, map_prod, eval_X, Complex.real_smul]
    ring
  rw [hdecomp]
  unfold collisionDerivative
  rw [iteratedFDeriv_fun_sum_apply
    (fun r _ => ((contDiff_const.mul (haP r)).contDiffAt).of_le (by simp))]
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  change D (fun θ => c r * aP r θ) 0 = 0
  rw [collisionDerivative_const_mul _ _ (haP r).contDiffAt, hcancel, mul_zero]

omit [DecidableEq ι] in
private theorem iteratedFDeriv_diagonalMultilinear_eq_zero
    {j k : ℕ} (hjk : j ≠ k) (T : Angles [×j]→L[ℝ] ℂ) :
    iteratedFDeriv ℝ k (fun θ => T (fun _ => θ)) 0 = 0 := by
  let p : FormalMultilinearSeries ℝ Angles ℂ := fun i => if h : j = i then h ▸ T else 0
  have hseries : HasFiniteFPowerSeriesOnBall (fun θ => T (fun _ => θ)) p 0 (j + 1) 1 := by
    refine HasFiniteFPowerSeriesOnBall.mk' ?_ (by simp) ?_
    · intro i hi
      have hne : j ≠ i := by omega
      simp [p, hne]
    · intro θ _
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_self j))]
      · simp [p]
      · intro i _ hi
        simp [p, Ne.symm hi]
  ext v : 1
  rw [hseries.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [p, hjk]

private theorem collisionDerivative_add_at {f g : Angles → ℂ} {x : Angles}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    D (f + g) x = D f x + D g x := by
  unfold collisionDerivative
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  rfl

/-- At zero in translated angles, the collision derivative of a product
with a smooth multiplier invariant under the reference stabilizer
comes entirely from the other factor. -/
theorem collisionDerivative_mul_spectrumInvariant_at_zero {a f : Angles → ℂ}
    (ha : ContDiff ℝ ∞ a)
    (haW : ∀ w : UnitaryWeylGroup ι n, (∀ i k, circlePoint (θ₀ (i, w i k)) =
      circlePoint (θ₀ (i, k))) → ∀ θ, a (permuteUnitaryAngles w θ) = a θ)
    (hf : ContDiffAt ℝ ∞ f 0) :
    D (fun θ => a θ * f θ) 0 = a 0 * D f 0 := by
  let T (j : ℕ) : Angles [×j]→L[ℝ] ℂ :=
    (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f 0
  let Q (θ : Angles) : ℂ := ∑ j ∈ Finset.range m, T j (fun _ => θ)
  have hQ : ContDiff ℝ ∞ Q := by
    simpa only [Q, Finset.sum_apply] using
      ContDiff.sum (s := Finset.range m) (fun j _ => contDiff_diagonalMultilinear (T j))
  have hjet (k : ℕ) (hk : k < m) : iteratedFDeriv ℝ k Q 0 = iteratedFDeriv ℝ k f 0 := by
    rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
      (contDiff_diagonalMultilinear (T j)).contDiffAt.of_le (by simp)),
      Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · ext v : 1
      rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
      have hperm (σ : Equiv.Perm (Fin k)) :
          T k (fun i => v (σ i)) = T k v := by
        change (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (v ∘ σ) =
          (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 v
        rw [Langlands.Analysis.iteratedFDeriv_comp_perm_of_contDiffAt hf (by simp) v σ]
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        T, smul_apply]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    · intro j _ hj
      exact iteratedFDeriv_diagonalMultilinear_eq_zero hj (T j)
  let b : Angles → ℂ := fun θ => a θ - a 0
  have hb : ContDiff ℝ ∞ b := ha.sub contDiff_const
  have hbW (w : UnitaryWeylGroup ι n) (hw : ∀ i k, circlePoint (θ₀ (i, w i k)) =
      circlePoint (θ₀ (i, k))) (θ : Angles) : b (permuteUnitaryAngles w θ) = b θ := by
    simp [b, haW w hw]
  have hD_Q : D (fun θ => b θ * Q θ) 0 = 0 := by
    simp only [Q, Finset.mul_sum]
    unfold collisionDerivative
    rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
      (hb.mul (contDiff_diagonalMultilinear (T j))).contDiffAt.of_le (by simp)),
      sum_apply]
    exact Finset.sum_eq_zero fun j hj =>
      collisionDerivative_mul_diagonalMultilinear_eq_zero hb hbW (Finset.mem_range.mp hj) (T j)
  have hr : ContDiffAt ℝ ∞ (fun θ => f θ - Q θ) 0 := hf.sub hQ.contDiffAt
  have hrem : iteratedFDeriv ℝ m (fun θ => b θ * (f θ - Q θ)) 0 = 0 := by
    apply norm_le_zero_iff.mp
    refine (norm_iteratedFDeriv_mul_le_at hb.contDiffAt hr m).trans_eq ?_
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj₀ : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      simp [b]
    · have hlt : m - j < m := by
        have := Finset.mem_range.mp hj
        omega
      change _ * ‖iteratedFDeriv ℝ (m - j) (f - Q) 0‖ = 0
      rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hQ.contDiffAt.of_le (by simp)), hjet _ hlt]
      simp
  have he : (fun θ => b θ * (f θ - Q θ)) = (fun θ => b θ * f θ) - (fun θ => b θ * Q θ) := by
    funext θ
    exact mul_sub _ _ _
  rw [he, iteratedFDeriv_sub_apply ((hb.contDiffAt.mul hf).of_le (by simp))
    ((hb.mul hQ).contDiffAt.of_le (by simp))] at hrem
  have hD_bf : D (fun θ => b θ * f θ) 0 = 0 := by
    have := congrArg (fun S : Angles [×m]→L[ℝ] ℂ =>
      S (fun j => rootDirection ι n ((collisionRoots ι n θ₀).equivFin.symm j)))
      (sub_eq_zero.mp hrem)
    exact this.trans hD_Q
  have he' : (fun θ => a θ * f θ) = (fun θ => b θ * f θ) + (fun θ => a 0 * f θ) := by
    funext θ
    dsimp [b]
    ring
  have hconst : ContDiffAt ℝ ∞ (fun θ => a 0 * f θ) 0 := contDiffAt_const.mul hf
  rw [he', collisionDerivative_add_at (hb.contDiffAt.mul hf) hconst,
    hD_bf, zero_add, collisionDerivative_const_mul _ _ hf]

/-- In the collision derivative limit, a smooth Weyl-invariant multiplier
contributes its value at zero when all the lower derivatives are bounded
along the approach filter. -/
theorem tendsto_collisionDerivative_mul_spectrumInvariant {a f : Angles → ℂ}
    {L : Filter Angles} {z : ℂ} (hL : L ≤ 𝓝 0)
    (ha : ContDiff ℝ ∞ a)
    (haW : ∀ w : UnitaryWeylGroup ι n, (∀ i k, circlePoint (θ₀ (i, w i k)) =
      circlePoint (θ₀ (i, k))) → ∀ θ, a (permuteUnitaryAngles w θ) = a θ)
    (hf : ∀ᶠ x in L, ContDiffAt ℝ ∞ f x)
    (hbound : ∀ j < m, IsBoundedUnder (· ≤ ·) L (fun x => ‖iteratedFDeriv ℝ j f x‖))
    (hlim : Tendsto (D f) L (𝓝 z)) :
    Tendsto (D (fun θ => a θ * f θ)) L (𝓝 (a 0 * z)) := by
  let b (x θ : Angles) : ℂ := a (x + θ) - a θ - (a x - a 0)
  let fAt (x θ : Angles) : ℂ := f (x + θ)
  let err (x : Angles) : ℂ := D (fun θ => b x θ * fAt x θ) 0
  let bound (x : Angles) : ℝ := ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
    ‖iteratedFDeriv ℝ j (b x) 0‖ * ‖iteratedFDeriv ℝ (m - j) f x‖
  have hb (x : Angles) : ContDiff ℝ ∞ (b x) :=
    ((ha.comp (contDiff_const.add contDiff_id)).sub ha).sub contDiff_const
  have hfAt (x : Angles) (hx : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fAt x) 0 := by
    have hx' : ContDiffAt ℝ ∞ f (x + 0) := by simpa only [add_zero] using hx
    exact hx'.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hD_trans (g : Angles → ℂ) (x : Angles) : D (fun θ => g (x + θ)) 0 = D g x := by
    simp only [collisionDerivative, iteratedFDeriv_comp_add_left, add_zero]
  have hbound_lim : Tendsto bound L (𝓝 0) := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        Tendsto (fun x => (Nat.choose m j : ℝ) * ‖iteratedFDeriv ℝ j (b x) 0‖ *
          ‖iteratedFDeriv ℝ (m - j) f x‖) L (𝓝 0) := by
      by_cases hj₀ : j = 0
      · subst j
        simpa [norm_iteratedFDeriv_zero, b] using
          (tendsto_const_nhds : Tendsto (fun _ : Angles => (0 : ℝ)) L (𝓝 0))
      · have hlt : m - j < m := by
          have := Finset.mem_range.mp hj
          omega
        have h_eq (x : Angles) : iteratedFDeriv ℝ j (b x) 0 =
            iteratedFDeriv ℝ j a x - iteratedFDeriv ℝ j a 0 := by
          let ax : Angles → ℂ := fun θ => a (x + θ)
          have hax : ContDiff ℝ ∞ ax := ha.comp (contDiff_const.add contDiff_id)
          have hax_sub : ContDiffAt ℝ j (ax - a) 0 :=
            (hax.sub ha).contDiffAt.of_le (by simp)
          have hconst : ContDiffAt ℝ j (fun _ : Angles => a x - a 0) 0 := contDiffAt_const
          change iteratedFDeriv ℝ j ((ax - a) - fun _ => a x - a 0) 0 = _
          rw [iteratedFDeriv_sub_apply hax_sub hconst,
            iteratedFDeriv_const_of_ne hj₀, Pi.zero_apply, sub_zero,
            iteratedFDeriv_sub_apply (hax.contDiffAt.of_le (by simp)) (ha.contDiffAt.of_le (by simp))]
          simp only [ax, iteratedFDeriv_comp_add_left, add_zero]
        have hc : Tendsto (iteratedFDeriv ℝ j a) L (𝓝 (iteratedFDeriv ℝ j a 0)) :=
          (ha.continuous_iteratedFDeriv (by simp)).continuousAt.tendsto.mono_left hL
        have hd : Tendsto (fun x => iteratedFDeriv ℝ j (b x) 0) L (𝓝 0) := by
          simpa only [h_eq, sub_self] using hc.sub_const (iteratedFDeriv ℝ j a 0)
        have hn : Tendsto (fun x => (Nat.choose m j : ℝ) * ‖iteratedFDeriv ℝ j (b x) 0‖)
            L (𝓝 0) := by
          simpa only [norm_zero, mul_zero] using hd.norm.const_mul (Nat.choose m j : ℝ)
        refine hn.zero_mul_isBoundedUnder_le ?_
        change IsBoundedUnder (· ≤ ·) L (fun x => ‖‖iteratedFDeriv ℝ (m - j) f x‖‖)
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hbound _ hlt
    simpa only [bound, Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (m + 1)) hterm
  let v (k : Fin m) : Angles :=
    rootDirection ι n ((collisionRoots ι n θ₀).equivFin.symm k)
  have herr : Tendsto err L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg (err x))
      ?_ (show Tendsto (fun x => bound x * ∏ k, ‖v k‖) L (𝓝 0) by
        simpa only [zero_mul] using hbound_lim.mul_const (∏ k, ‖v k‖))
    filter_upwards [hf] with x hx
    have hnorm := norm_iteratedFDeriv_mul_le_at (hb x).contDiffAt (hfAt x hx) m
    have hle : ‖iteratedFDeriv ℝ m (fun θ => b x θ * fAt x θ) 0‖ ≤ bound x := by
      simpa only [bound, fAt, iteratedFDeriv_comp_add_left, add_zero] using hnorm
    exact ((iteratedFDeriv ℝ m (fun θ => b x θ * fAt x θ) 0).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun k _ => norm_nonneg (v k)))
  have heq : (fun x => a x * D f x + err x) =ᶠ[L] D (fun θ => a θ * f θ) := by
    filter_upwards [hf] with x hx
    have hfx := hfAt x hx
    have hcfx : ContDiffAt ℝ ∞ (fun θ => (a x - a 0) * fAt x θ) 0 :=
      contDiffAt_const.mul hfx
    have he : (fun θ => a (x + θ) * f (x + θ)) =
        ((fun θ => a θ * fAt x θ) + (fun θ => (a x - a 0) * fAt x θ)) +
          (fun θ => b x θ * fAt x θ) := by
      funext θ
      change a (x + θ) * f (x + θ) =
        a θ * fAt x θ + (a x - a 0) * fAt x θ + b x θ * fAt x θ
      dsimp [b, fAt]
      ring
    rw [← hD_trans (fun θ => a θ * f θ) x, he,
      collisionDerivative_add_at (show ContDiffAt ℝ ∞
        ((fun θ => a θ * fAt x θ) + (fun θ => (a x - a 0) * fAt x θ)) 0 from
          (ha.contDiffAt.mul hfx).add hcfx)
        ((hb x).contDiffAt.mul hfx),
      collisionDerivative_add_at (ha.contDiffAt.mul hfx) hcfx,
      collisionDerivative_mul_spectrumInvariant_at_zero ha haW hfx,
      collisionDerivative_const_mul _ _ hfx, ← add_mul, add_sub_cancel, hD_trans f x]
  have ham : Tendsto a L (𝓝 (a 0)) := ha.continuous.continuousAt.tendsto.mono_left hL
  simpa only [add_zero] using ((ham.mul hlim).add herr).congr' heq

/-- At the origin, a smooth Weyl-invariant multiplier contributes its value
at zero to the collision derivative. -/
theorem collisionDerivative_mul_invariant_at_zero {a f : Angles → ℂ}
    (ha : ContDiff ℝ ∞ a) (haW : ∀ w θ, a (permuteUnitaryAngles w θ) = a θ)
    (hf : ContDiffAt ℝ ∞ f 0) :
    collisionDerivative ι n 0 (fun θ => a θ * f θ) 0 = a 0 * collisionDerivative ι n 0 f 0 :=
  collisionDerivative_mul_spectrumInvariant_at_zero ha (fun w _ => haW w) hf

/-- In the limit at the origin, the smooth Weyl-invariant multiplier
contributes its value at zero when all the lower derivatives are bounded. -/
theorem tendsto_collisionDerivative_mul_invariant {a f : Angles → ℂ}
    {L : Filter Angles} {z : ℂ} (hL : L ≤ 𝓝 0)
    (ha : ContDiff ℝ ∞ a) (haW : ∀ w θ, a (permuteUnitaryAngles w θ) = a θ)
    (hf : ∀ᶠ x in L, ContDiffAt ℝ ∞ f x)
    (hbound : ∀ j < (collisionRoots ι n (0 : Angles)).card,
      IsBoundedUnder (· ≤ ·) L (fun x => ‖iteratedFDeriv ℝ j f x‖))
    (hlim : Tendsto (collisionDerivative ι n 0 f) L (𝓝 z)) :
    Tendsto (collisionDerivative ι n 0 (fun θ => a θ * f θ)) L (𝓝 (a 0 * z)) :=
  tendsto_collisionDerivative_mul_spectrumInvariant hL ha (fun w _ => haW w) hf hbound hlim

end

end Langlands.RealReductive
