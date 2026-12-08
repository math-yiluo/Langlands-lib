import Langlands.Representation.RealReductive.UnitaryExponentialVandermonde

/-!
# Exponential Vandermonde factors at an arbitrary collision point

The group Vandermonde in translated angles is the collision-root linear
Vandermonde times a nonzero reference factor and a smooth multiplier
of value one at zero. The multiplier is invariant under permutations
preserving the reference circle entries.
-/

open Filter Function
open scoped BigOperators ContDiff Topology

namespace Langlands.RealReductive

noncomputable section

private def pairAngles (x y : ℝ) : TorusAngles Unit 2 :=
  fun q => if q.2 = 0 then x else y

private def pairExponentialMultiplier (x y : ℝ) : ℂ :=
  circlePoint ((x + y) / 2) * (Real.sinc ((x - y) / 2) : ℂ)

private theorem pairExponentialMultiplier_eq (x y : ℝ) :
    pairExponentialMultiplier x y = unitaryExponentialVandermondeFactor (pairAngles x y) := by
  simp [pairExponentialMultiplier, pairAngles, unitaryExponentialVandermondeFactor, Fin.prod_univ_two]

private theorem circlePoint_sub_eq_pairExponentialMultiplier (x y : ℝ) :
    circlePoint x - circlePoint y =
      pairExponentialMultiplier x y * (((x - y : ℝ) : ℂ) * Complex.I) := by
  have h := vandermonde_eq_unitaryExponentialVandermonde (pairAngles x y)
  rw [← pairExponentialMultiplier_eq] at h
  simpa [vandermonde, unitaryLieVandermonde, pairAngles, Fin.prod_univ_two,
    sub_mul] using h

private def normalizedExponentialRoot (a b : ℂ) (x y : ℝ) : ℂ :=
  if a = b then pairExponentialMultiplier x y
  else (a * circlePoint x - b * circlePoint y) / (a - b)

private theorem normalizedExponentialRoot_swap (a b : ℂ) (x y : ℝ) :
    normalizedExponentialRoot b a y x = normalizedExponentialRoot a b x y := by
  by_cases hab : a = b
  · subst b
    simp [normalizedExponentialRoot, pairExponentialMultiplier, add_comm y x,
      show (y - x) / 2 = -((x - y) / 2) by ring, Real.sinc_neg]
  · simp only [normalizedExponentialRoot, ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    rw [← neg_sub (a * circlePoint x) (b * circlePoint y), ← neg_sub a b, neg_div_neg_eq]

private theorem normalizedExponentialRoot_zero (a b : ℂ) :
    normalizedExponentialRoot a b 0 0 = 1 := by
  by_cases hab : a = b
  · simp [normalizedExponentialRoot, hab, pairExponentialMultiplier, circlePoint_zero]
  · simp [normalizedExponentialRoot, hab, circlePoint_zero, div_self (sub_ne_zero.mpr hab)]

private theorem contDiff_normalizedExponentialRoot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℂ)
    {x y : E → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun z => normalizedExponentialRoot a b (x z) (y z)) := by
  by_cases hab : a = b
  · simp only [normalizedExponentialRoot, ite_eq_left hab, pairExponentialMultiplier_eq]
    have hpair : ContDiff ℝ ∞ (fun z => pairAngles (x z) (y z)) := by
      apply contDiff_pi.mpr
      intro q
      by_cases hq : q.2 = 0
      · simpa only [pairAngles, ite_eq_left hq] using hx
      · simpa only [pairAngles, ite_eq_right hq] using hy
    exact contDiff_unitaryExponentialVandermondeFactor.comp hpair
  · simp only [normalizedExponentialRoot, ite_eq_right hab]
    exact ((contDiff_const.mul (contDiff_circlePoint.comp hx)).sub
      (contDiff_const.mul (contDiff_circlePoint.comp hy))).div_const _

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n
local notation "Root" => ι × Fin n × Fin n

private def positiveUnitaryRoots : Finset Root := Finset.univ.filter fun r => r.2.1 < r.2.2

private abbrev rootValue (θ : Angles) (i : ι) (k : Fin n) : ℂ := circlePoint (θ (i, k))

/-- The product of the linear root differences in the collision directions. -/
def unitaryCollisionLinearVandermonde (θ₀ x : Angles) : ℂ :=
  ∏ r ∈ collisionRoots ι n θ₀, (((x (r.1, r.2.1) - x (r.1, r.2.2) : ℝ) : ℂ) * Complex.I)

theorem contDiff_unitaryCollisionLinearVandermonde (θ₀ : Angles) :
    ContDiff ℝ ∞ (unitaryCollisionLinearVandermonde θ₀) := by
  unfold unitaryCollisionLinearVandermonde
  refine contDiff_prod fun r _ => ?_
  have hl : ContDiff ℝ ∞ (fun x : Angles => x (r.1, r.2.1) - x (r.1, r.2.2)) :=
    (contDiff_apply ℝ _ _).sub (contDiff_apply ℝ _ _)
  exact (Complex.ofRealCLM.contDiff.comp hl).mul contDiff_const

/-- One reference eigenvalue per collision root, and one reference difference
per separated root. -/
def unitaryCollisionExponentialConstant (θ₀ : Angles) : ℂ :=
  ∏ r ∈ positiveUnitaryRoots (ι := ι) (n := n),
    if rootValue θ₀ r.1 r.2.1 = rootValue θ₀ r.1 r.2.2 then rootValue θ₀ r.1 r.2.1
    else rootValue θ₀ r.1 r.2.1 - rootValue θ₀ r.1 r.2.2

/-- Smooth normalized exponential factor for the translated Vandermonde. -/
def unitaryCollisionExponentialMultiplier (θ₀ x : Angles) : ℂ :=
  ∏ r ∈ positiveUnitaryRoots (ι := ι) (n := n),
    normalizedExponentialRoot (rootValue θ₀ r.1 r.2.1) (rootValue θ₀ r.1 r.2.2)
      (x (r.1, r.2.1)) (x (r.1, r.2.2))

theorem unitaryCollisionExponentialConstant_ne_zero (θ₀ : Angles) :
    unitaryCollisionExponentialConstant θ₀ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  split
  · exact Complex.exp_ne_zero _
  · exact sub_ne_zero.mpr ‹_›

theorem contDiff_unitaryCollisionExponentialMultiplier (θ₀ : Angles) :
    ContDiff ℝ ∞ (unitaryCollisionExponentialMultiplier θ₀) :=
  contDiff_prod fun _ _ =>
    contDiff_normalizedExponentialRoot _ _ (contDiff_apply ℝ _ _) (contDiff_apply ℝ _ _)

@[simp] theorem unitaryCollisionExponentialMultiplier_zero (θ₀ : Angles) :
    unitaryCollisionExponentialMultiplier θ₀ 0 = 1 := by
  simp [unitaryCollisionExponentialMultiplier, normalizedExponentialRoot_zero]

/-- Exact factorization in the translated angles. -/
theorem vandermonde_add_eq_unitaryCollisionExponential (θ₀ x : Angles) :
    vandermonde ι n (θ₀ + x) = unitaryCollisionExponentialConstant θ₀ *
      unitaryCollisionLinearVandermonde θ₀ x * unitaryCollisionExponentialMultiplier θ₀ x := by
  rw [vandermonde, unitaryCollisionExponentialConstant, unitaryCollisionLinearVandermonde,
    unitaryCollisionExponentialMultiplier]
  simp only [positiveUnitaryRoots, collisionRoots, Finset.prod_filter, Fintype.prod_prod_type]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ =>
    Finset.prod_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp only [hkl, true_and, ite_true, rootValue, Pi.add_apply, circlePoint_add]
    by_cases h : rootValue θ₀ i k = rootValue θ₀ i l
    · simp only [h, ite_true, normalizedExponentialRoot]
      rw [← mul_sub, circlePoint_sub_eq_pairExponentialMultiplier]
      ring
    · simp only [h, ite_false, normalizedExponentialRoot, mul_one]
      exact (mul_div_cancel₀ _ (sub_ne_zero.mpr h)).symm
  · simp [hkl]

private def sortPermutedRoot (w : UnitaryWeylGroup ι n) (r : Root) : Root :=
  (r.1, min (w r.1 r.2.1) (w r.1 r.2.2), max (w r.1 r.2.1) (w r.1 r.2.2))

private theorem sortPermutedRoot_mem (w : UnitaryWeylGroup ι n) {r : Root}
    (hr : r ∈ positiveUnitaryRoots) : sortPermutedRoot w r ∈ positiveUnitaryRoots := by
  obtain ⟨i, k, l⟩ := r
  have hkl : k < l := (Finset.mem_filter.mp hr).2
  have hne : w i k ≠ w i l := fun h => hkl.ne ((w i).injective h)
  rcases lt_or_gt_of_ne hne with h | h <;> simp [positiveUnitaryRoots, sortPermutedRoot, h, h.le]

omit [Fintype ι] in
private theorem sortPermutedRoot_inv (w : UnitaryWeylGroup ι n) {r : Root} (hr : r.2.1 < r.2.2) :
    sortPermutedRoot w⁻¹ (sortPermutedRoot w r) = r := by
  obtain ⟨i, k, l⟩ := r
  have hne : w i k ≠ w i l := fun h => hr.ne ((w i).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [sortPermutedRoot, min_eq_left h.le, max_eq_right h.le,
      min_eq_left hr.le, max_eq_right hr.le]
  · simp [sortPermutedRoot, min_eq_right h.le, max_eq_left h.le,
      min_eq_right hr.le, max_eq_left hr.le]

private def positiveRootPerm (w : UnitaryWeylGroup ι n) :
    Equiv.Perm ↥(positiveUnitaryRoots (ι := ι) (n := n)) where
  toFun r := ⟨sortPermutedRoot w r, sortPermutedRoot_mem w r.2⟩
  invFun r := ⟨sortPermutedRoot w⁻¹ r, sortPermutedRoot_mem w⁻¹ r.2⟩
  left_inv r := Subtype.ext (sortPermutedRoot_inv w (Finset.mem_filter.mp r.2).2)
  right_inv r := Subtype.ext (by
    simpa only [inv_inv] using sortPermutedRoot_inv w⁻¹ (Finset.mem_filter.mp r.2).2)

/-- The smooth factor depends symmetrically on each pair of indices. A
permutation fixing the reference spectrum thus preserves the multiplier. -/
theorem unitaryCollisionExponentialMultiplier_permute {θ₀ : Angles}
    (w : UnitaryWeylGroup ι n)
    (hw : ∀ i k, circlePoint (θ₀ (i, w i k)) = circlePoint (θ₀ (i, k)))
    (x : Angles) :
    unitaryCollisionExponentialMultiplier θ₀ (permuteUnitaryAngles w x) =
      unitaryCollisionExponentialMultiplier θ₀ x := by
  let g (y : Angles) (r : Root) :=
    normalizedExponentialRoot (rootValue θ₀ r.1 r.2.1) (rootValue θ₀ r.1 r.2.2)
      (y (r.1, r.2.1)) (y (r.1, r.2.2))
  have hg (y : Angles) : unitaryCollisionExponentialMultiplier θ₀ y =
      ∏ r : ↥(positiveUnitaryRoots (ι := ι) (n := n)), g y r :=
    (Finset.prod_coe_sort positiveUnitaryRoots (g y)).symm
  rw [hg, hg, ← Equiv.prod_comp (positiveRootPerm w) (fun r => g x r)]
  refine Finset.prod_congr rfl fun ⟨⟨i, k, l⟩, hr⟩ _ => ?_
  have hkl : k < l := (Finset.mem_filter.mp hr).2
  have hne : w i k ≠ w i l := fun h => hkl.ne ((w i).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [g, positiveRootPerm, sortPermutedRoot, permuteUnitaryAngles, hw,
      min_eq_left h.le, max_eq_right h.le]
  · simp [g, positiveRootPerm, sortPermutedRoot, permuteUnitaryAngles, hw,
      min_eq_right h.le, max_eq_left h.le, normalizedExponentialRoot_swap]

/-- Through a neighborhood of the reference point, regularity is the
nonvanishing of the linear collision Vandermonde. -/
theorem eventually_vandermonde_add_ne_zero_iff_unitaryCollisionLinearVandermonde_ne_zero
    (θ₀ : Angles) : ∀ᶠ x in 𝓝 (0 : Angles),
    vandermonde ι n (θ₀ + x) ≠ 0 ↔ unitaryCollisionLinearVandermonde θ₀ x ≠ 0 := by
  have hnear : ∀ᶠ x in 𝓝 (0 : Angles), unitaryCollisionExponentialMultiplier θ₀ x ≠ 0 :=
    (contDiff_unitaryCollisionExponentialMultiplier θ₀).continuous.continuousAt.eventually_ne
      (by simp)
  filter_upwards [hnear] with x hx
  rw [vandermonde_add_eq_unitaryCollisionExponential, mul_ne_zero_iff, mul_ne_zero_iff,
    and_iff_right (unitaryCollisionExponentialConstant_ne_zero θ₀), and_iff_left hx]

variable [DecidableEq ι]

/-- In the reference derivative, the smooth multiplier contributes one
and only the nonzero constant multiplies the linear derivative. -/
theorem collisionDerivative_vandermonde_eq_unitaryCollisionLinearVandermonde (θ₀ : Angles) :
    collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ =
      unitaryCollisionExponentialConstant θ₀ *
        collisionDerivative ι n θ₀ (unitaryCollisionLinearVandermonde θ₀) 0 := by
  let C := unitaryCollisionExponentialConstant θ₀
  let a := unitaryCollisionExponentialMultiplier θ₀
  let P := unitaryCollisionLinearVandermonde θ₀
  have ha : ContDiff ℝ ∞ a := contDiff_unitaryCollisionExponentialMultiplier θ₀
  have ha₀ : a 0 = 1 := unitaryCollisionExponentialMultiplier_zero θ₀
  have hsub : Continuous (fun θ : Angles => θ - θ₀) := continuous_id.sub continuous_const
  have haθ : a (θ₀ - θ₀) = 1 := by rw [sub_self, ha₀]
  have hnonzero : a (θ₀ - θ₀) ≠ 0 := haθ ▸ one_ne_zero
  have hInv : ContDiffAt ℝ ∞ (fun θ => (a (θ - θ₀))⁻¹) θ₀ :=
    ((ha.comp (contDiff_id.sub contDiff_const)).contDiffAt).inv hnonzero
  have hg : (fun θ => C * P (θ - θ₀)) =ᶠ[𝓝 θ₀]
      (fun θ => vandermonde ι n θ * (a (θ - θ₀))⁻¹) := by
    filter_upwards [(ha.continuous.comp hsub).continuousAt.eventually_ne
      (show a (θ₀ - θ₀) ≠ 0 from hnonzero)] with θ hθ
    change a (θ - θ₀) ≠ 0 at hθ
    have hV := vandermonde_add_eq_unitaryCollisionExponential θ₀ (θ - θ₀)
    rw [show θ₀ + (θ - θ₀) = θ by abel] at hV
    change vandermonde ι n θ = C * P (θ - θ₀) * a (θ - θ₀) at hV
    rw [hV, mul_assoc, mul_inv_cancel₀ hθ, mul_one]
  have hD : collisionDerivative ι n θ₀ (fun θ => C * P (θ - θ₀)) θ₀ =
      collisionDerivative ι n θ₀ (fun θ => vandermonde ι n θ * (a (θ - θ₀))⁻¹) θ₀ := by
    unfold collisionDerivative
    rw [(hg.iteratedFDeriv ℝ _).eq_of_nhds]
  rw [collisionDerivative_vandermonde_mul _ hInv, haθ, inv_one, mul_one] at hD
  rw [← hD]
  have htrans :
      collisionDerivative ι n θ₀ (fun θ => C * P (θ - θ₀)) θ₀ =
        collisionDerivative ι n θ₀ (fun θ => C * P θ) 0 := by
    unfold collisionDerivative
    rw [iteratedFDeriv_comp_sub (f := fun x => C * P x), sub_self]
  rw [htrans, collisionDerivative_const_mul _ _ (contDiff_unitaryCollisionLinearVandermonde θ₀).contDiffAt]

end

end Langlands.RealReductive
