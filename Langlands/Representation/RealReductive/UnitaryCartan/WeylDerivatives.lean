import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Weyl transport of collision derivatives -/

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace Langlands.RealReductive

section SmoothSymmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {x : E}

private theorem iteratedFDeriv_cons_cons {k : ℕ} (u v : E) (m : Fin k → E) :
    iteratedFDeriv ℝ (k + 2) f x (Fin.cons u (Fin.cons v m)) =
      iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ k f) x ![u, v] m := by
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_two_apply, iteratedFDeriv_succ_eq_comp_left]
  let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
  let g := fderiv ℝ (iteratedFDeriv ℝ k f)
  change fderiv ℝ (e ∘ g) x u (Fin.cons v m) = (fderiv ℝ g x u v) m
  exact congrArg (fun D : E →L[ℝ] E [×(k + 1)]→L[ℝ] F => D u (Fin.cons v m))
    (e.comp_fderiv (f := g) (x := x))

private theorem iteratedFDeriv_swap_adjacent (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {k : ℕ} (i : Fin k) (m : Fin (k + 1) → E) (hx : x ∈ s) :
    iteratedFDeriv ℝ (k + 1) f x (m ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (k + 1) f x m := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have hm : Fin.cons (m 0) (Fin.cons (Fin.tail m 0) (Fin.tail (Fin.tail m))) = m := by
        rw [Fin.cons_self_tail, Fin.cons_self_tail]
      change iteratedFDeriv ℝ (k + 2) f x (m ∘ Equiv.swap 0 1) =
        iteratedFDeriv ℝ (k + 2) f x m
      have hswap := Matrix.cons_cons_comp_swap_zero_one (m 0) (Fin.tail m 0)
        (Fin.tail (Fin.tail m))
      simp only [Matrix.vecCons] at hswap
      rw [← hm, hswap, iteratedFDeriv_cons_cons, iteratedFDeriv_cons_cons]
      have h₂ : ContDiffAt ℝ 2 (iteratedFDeriv ℝ k f) x :=
        ((hf x hx).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right (by simp)
      exact congrArg (fun D : E [×k]→L[ℝ] F => D (Fin.tail (Fin.tail m)))
        (h₂.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons
    | succ i =>
      have hswap := Matrix.cons_swap (m 0) (Fin.tail m) i.castSucc i.succ
      simp only [Matrix.vecCons] at hswap
      rw [Fin.castSucc_succ, ← Fin.cons_self_tail m, ← hswap]
      have hd (y : E) (hy : y ∈ s) : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) y :=
        ((hf y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv (by
          exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k + 1)))
      rw [(hd x hx).iteratedFDeriv_succ_apply_left', (hd x hx).iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons]
      have he : (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail m ∘ Equiv.swap i.castSucc i.succ))
          =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail m) :=
        Filter.Eventually.mono (hs.mem_nhds hx) fun y hy => ih i (Fin.tail m) hy
      exact congrArg (fun D : E →L[ℝ] F => D (m 0)) he.fderiv_eq

private theorem iteratedFDeriv_comp_perm_of_smooth (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hx : x ∈ s) {k : ℕ} (σ : Equiv.Perm (Fin k)) (m : Fin k → E) :
    iteratedFDeriv ℝ k f x (m ∘ σ) = iteratedFDeriv ℝ k f x m := by
  cases k with
  | zero =>
    rw [show σ = 1 from Subsingleton.elim _ _]
    rfl
  | succ k =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    refine Submonoid.closure_induction
      (motive := fun (τ : Equiv.Perm (Fin (k + 1))) _ =>
        ∀ v, iteratedFDeriv ℝ (k + 1) f x (v ∘ τ) = iteratedFDeriv ℝ (k + 1) f x v)
      ?_ (fun _ => rfl) ?_ hσ m
    · rintro _ ⟨i, rfl⟩ v
      exact iteratedFDeriv_swap_adjacent hs hf i v hx
    · intro a b _ _ ha hb v
      exact (hb (v ∘ a)).trans (ha v)

private theorem iteratedFDeriv_comp_equiv_of_smooth (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hx : x ∈ s) {a b : ℕ} (e : Fin a ≃ Fin b) (m : Fin b → E) :
    iteratedFDeriv ℝ a f x (m ∘ e) = iteratedFDeriv ℝ b f x m := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst b
  exact iteratedFDeriv_comp_perm_of_smooth hs hf hx e m

end SmoothSymmetry

variable {ι : Type*} {n : ℕ}

local notation "W" => UnitaryWeylGroup ι n
local notation "A" => TorusAngles ι n
local notation "R" => ι × Fin n × Fin n

private def unitaryAngleIndexEquiv (w : W) : Equiv.Perm (ι × Fin n) where
  toFun := fun a => (a.1, w a.1 a.2)
  invFun := fun a => (a.1, (w a.1)⁻¹ a.2)
  left_inv := fun a => by simp
  right_inv := fun a => by simp

/-- The coordinate permutation of the angle space as a continuous linear equivalence. -/
def permuteUnitaryAnglesLinear (w : W) : A ≃L[ℝ] A :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι × Fin n => ℝ) (unitaryAngleIndexEquiv w)).symm

@[simp] theorem permuteUnitaryAnglesLinear_apply (w : W) (θ : A) :
    permuteUnitaryAnglesLinear w θ = permuteUnitaryAngles w θ := rfl

@[simp] theorem permuteUnitaryAnglesLinear_symm (w : W) :
    (permuteUnitaryAnglesLinear w).symm = permuteUnitaryAnglesLinear w⁻¹ := by
  ext θ a
  change Equiv.piCongrLeft (fun _ : ι × Fin n => ℝ) (unitaryAngleIndexEquiv w) θ a =
    θ (a.1, (w a.1)⁻¹ a.2)
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

variable [Fintype ι]

/-- The product of the signs of the Weyl permutations in the matrix factors. -/
def unitaryWeylSign (w : W) : ℂ := ∏ i, ((w i).sign : ℂ)

theorem unitaryWeylSign_ne_zero (w : W) : unitaryWeylSign w ≠ 0 := by
  unfold unitaryWeylSign
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Units.ne_zero (w i).sign

/-- The Vandermonde alternates under the Weyl permutations. -/
theorem vandermonde_permuteUnitaryAngles (w : W) (θ : A) :
    vandermonde ι n (permuteUnitaryAngles w θ) = unitaryWeylSign w * vandermonde ι n θ := by
  classical
  have hprod (g : Fin n → Fin n → ℂ) (k : Fin n) :
      (∏ l, if k < l then g k l else 1) = ∏ l ∈ Finset.Ioi k, g k l := by
    rw [← Finset.prod_filter]
    congr 1
    ext l
    simp
  simp only [vandermonde, unitaryWeylSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let g (k l : Fin n) := circlePoint (θ (i, k)) - circlePoint (θ (i, l))
  change (∏ k, ∏ l, if k < l then g (w i k) (w i l) else 1) =
    ((w i).sign : ℂ) * ∏ k, ∏ l, if k < l then g k l else 1
  simp_rw [hprod (fun k l => g (w i k) (w i l)), hprod g]
  refine (w i).prod_Ioi_comp_eq_sign_mul_prod ?_
  intro k l
  exact (neg_sub _ _).symm

theorem vandermonde_ne_zero_permute_iff (w : W) (θ : A) :
    vandermonde ι n (permuteUnitaryAngles w θ) ≠ 0 ↔ vandermonde ι n θ ≠ 0 := by
  rw [vandermonde_permuteUnitaryAngles, mul_ne_zero_iff, and_iff_right (unitaryWeylSign_ne_zero w)]

private def sortedWeylRoot (w : W) (r : R) : R :=
  (r.1, min (w r.1 r.2.1) (w r.1 r.2.2), max (w r.1 r.2.1) (w r.1 r.2.2))

private theorem sortedWeylRoot_mem (w : W) (θ : A) {r : R}
    (hr : r ∈ collisionRoots ι n (permuteUnitaryAngles w θ)) :
    sortedWeylRoot w r ∈ collisionRoots ι n θ := by
  obtain ⟨i, k, l⟩ := r
  have ⟨hkl, hθ⟩ := (Finset.mem_filter.mp hr).2
  change k < l at hkl
  change circlePoint (θ (i, w i k)) = circlePoint (θ (i, w i l)) at hθ
  have hne : w i k ≠ w i l := fun h => hkl.ne ((w i).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [sortedWeylRoot, collisionRoots, h, min_eq_left h.le, max_eq_right h.le, hθ]
  · simp [sortedWeylRoot, collisionRoots, h, min_eq_right h.le, max_eq_left h.le, hθ.symm]

omit [Fintype ι] in
private theorem sortedWeylRoot_inv (w : W) {r : R} (hr : r.2.1 < r.2.2) :
    sortedWeylRoot w⁻¹ (sortedWeylRoot w r) = r := by
  obtain ⟨i, k, l⟩ := r
  have hne : w i k ≠ w i l := fun h => hr.ne ((w i).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [sortedWeylRoot, min_eq_left h.le, max_eq_right h.le,
      min_eq_left hr.le, max_eq_right hr.le]
  · simp [sortedWeylRoot, min_eq_right h.le, max_eq_left h.le,
      min_eq_right hr.le, max_eq_left hr.le]

private def collisionRootsWeylEquiv (w : W) (θ : A) :
    (collisionRoots ι n (permuteUnitaryAngles w θ)) ≃ (collisionRoots ι n θ) where
  toFun r := ⟨sortedWeylRoot w r, sortedWeylRoot_mem w θ r.2⟩
  invFun r := ⟨sortedWeylRoot w⁻¹ r, by
    apply sortedWeylRoot_mem w⁻¹ (permuteUnitaryAngles w θ)
    simpa only [permuteUnitaryAngles_mul, mul_inv_cancel, permuteUnitaryAngles_one] using r.2⟩
  left_inv r := Subtype.ext (sortedWeylRoot_inv w (Finset.mem_filter.mp r.2).2.1)
  right_inv r := Subtype.ext (by
    simpa only [inv_inv] using sortedWeylRoot_inv w⁻¹ (r := r.1)
      (Finset.mem_filter.mp r.2).2.1)

private def weylRootSign (w : W) (r : R) : ℝ :=
  if w r.1 r.2.1 < w r.1 r.2.2 then 1 else -1

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem permuteUnitaryAnglesLinear_single (w : W) (i : ι) (k : Fin n) :
    permuteUnitaryAnglesLinear w (Pi.single (i, w i k) (1 : ℝ)) = Pi.single (i, k) 1 := by
  funext a
  change Pi.single (M := fun _ => ℝ) (unitaryAngleIndexEquiv w (i, k)) 1
      (unitaryAngleIndexEquiv w a) =
    Pi.single (M := fun _ => ℝ) (i, k) 1 a
  simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]

omit [Fintype ι] in
private theorem permuteUnitaryAnglesLinear_rootDirection (w : W) {r : R}
    (hr : r.2.1 < r.2.2) :
    permuteUnitaryAnglesLinear w (rootDirection ι n (sortedWeylRoot w r)) =
      weylRootSign w r • rootDirection ι n r := by
  obtain ⟨i, k, l⟩ := r
  have hne : w i k ≠ w i l := fun h => hr.ne ((w i).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [sortedWeylRoot, weylRootSign, rootDirection, h, min_eq_left h.le, max_eq_right h.le,
      map_sub, permuteUnitaryAnglesLinear_single, -permuteUnitaryAnglesLinear_apply]
  · simp [sortedWeylRoot, weylRootSign, rootDirection, h.not_gt, min_eq_right h.le, max_eq_left h.le,
      map_sub, permuteUnitaryAnglesLinear_single, neg_sub, -permuteUnitaryAnglesLinear_apply]

/-- The product of the signs by which the sorted collision roots change orientation. -/
def unitaryCollisionOrientation (w : W) (θ₀ : A) : ℝ :=
  ∏ r ∈ collisionRoots ι n (permuteUnitaryAngles w θ₀), weylRootSign w r

omit [DecidableEq ι] in
theorem unitaryCollisionOrientation_ne_zero (w : W) (θ₀ : A) :
    unitaryCollisionOrientation w θ₀ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  unfold weylRootSign
  split <;> simp

/-- Pulling a function back by a Weyl permutation transports its collision derivative
with the product of the root orientation signs. The function need only be smooth on an open
set containing the permuted evaluation point. -/
theorem collisionDerivative_comp_permuteUnitaryAngles (w : W) (θ₀ : A) {F : A → ℂ}
    {s : Set A} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ F s)
    {θ : A} (hθ : permuteUnitaryAngles w θ ∈ s) :
    collisionDerivative ι n θ₀ (F ∘ permuteUnitaryAngles w) θ =
      unitaryCollisionOrientation w θ₀ •
        collisionDerivative ι n (permuteUnitaryAngles w θ₀) F (permuteUnitaryAngles w θ) := by
  let P := permuteUnitaryAnglesLinear w
  let c := collisionRoots ι n θ₀
  let d := collisionRoots ι n (permuteUnitaryAngles w θ₀)
  let e := d.equivFin.symm.trans ((collisionRootsWeylEquiv w θ₀).trans c.equivFin)
  let m (j : Fin c.card) := rootDirection ι n (c.equivFin.symm j)
  let v (j : Fin d.card) := rootDirection ι n (d.equivFin.symm j)
  let a (j : Fin d.card) := weylRootSign w (d.equivFin.symm j)
  have hpre : IsOpen (P ⁻¹' s) := hs.preimage P.continuous
  have hθ' : P θ ∈ s := hθ
  have hp : ContDiffOn ℝ ∞ (F ∘ P) (P ⁻¹' s) :=
    hf.comp P.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hchain := P.iteratedFDerivWithin_comp_right F hs.uniqueDiffOn hθ' d.card
  rw [iteratedFDerivWithin_of_isOpen _ hpre hθ', iteratedFDerivWithin_of_isOpen _ hs hθ'] at hchain
  have hm : (fun j => P ((m ∘ e) j)) = fun j => a j • v j := by
    funext j
    have hr := (d.equivFin.symm j).2
    simp only [m, e, a, v, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact permuteUnitaryAnglesLinear_rootDirection w (Finset.mem_filter.mp hr).2.1
  have ha : ∏ j, a j = unitaryCollisionOrientation w θ₀ := by
    rw [show (∏ j, a j) = ∏ r : d, weylRootSign w r from
      d.equivFin.symm.prod_comp (fun r : d => weylRootSign w r), Finset.prod_coe_sort]
    rfl
  change iteratedFDeriv ℝ c.card (F ∘ P) θ m =
    unitaryCollisionOrientation w θ₀ • iteratedFDeriv ℝ d.card F (P θ) v
  rw [← iteratedFDeriv_comp_equiv_of_smooth hpre hp hθ' e m, hchain]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
  rw [hm, ContinuousMultilinearMap.map_smul_univ, ha]

/-- A constant multiplier can be taken outside the collision derivative. -/
theorem collisionDerivative_const_mul (θ₀ : A) (z : ℂ) {F : A → ℂ} {θ : A}
    (hf : ContDiffAt ℝ ∞ F θ) :
    collisionDerivative ι n θ₀ (fun x => z * F x) θ =
      z * collisionDerivative ι n θ₀ F θ := by
  unfold collisionDerivative
  rw [show iteratedFDeriv ℝ (collisionRoots ι n θ₀).card (fun x => z * F x) θ =
      z • iteratedFDeriv ℝ (collisionRoots ι n θ₀).card F θ from
    iteratedFDeriv_const_smul_apply' (a := z) (hf.of_le (by simp))]
  rfl

/-- For the Vandermonde, collision transport also equals multiplication by the full Weyl sign. -/
theorem collisionDerivative_vandermonde_permute (w : W) (θ₀ θ : A) :
    unitaryCollisionOrientation w θ₀ •
        collisionDerivative ι n (permuteUnitaryAngles w θ₀)
          (vandermonde ι n) (permuteUnitaryAngles w θ) =
      unitaryWeylSign w * collisionDerivative ι n θ₀ (vandermonde ι n) θ := by
  have hV : ContDiff ℝ ∞ (vandermonde ι n) := contDiff_unitaryVandermonde
  have h := collisionDerivative_comp_permuteUnitaryAngles w θ₀ isOpen_univ
    hV.contDiffOn (θ := θ) (mem_univ _)
  rw [show vandermonde ι n ∘ permuteUnitaryAngles w =
      (fun x => unitaryWeylSign w * vandermonde ι n x) from
    funext (vandermonde_permuteUnitaryAngles w), collisionDerivative_const_mul θ₀ _ hV.contDiffAt] at h
  exact h.symm

end Langlands.RealReductive
