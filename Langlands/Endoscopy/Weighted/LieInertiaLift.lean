import Langlands.Cohomology.Tate.NormZeroCocycle
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! # Lifts from a column of the fundamental cocycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open CategoryTheory groupCohomology

universe u v w

variable {R G : Type u} [CommRing R] [Group G] (A : Rep.{u} R G)
  (a : cocycles₂ A) (σ : G)

/-- The column at `σ`, corrected by translates of a single element. -/
def inertiaColumn (u : A) (t : G) : A := a (t, σ) - A.ρ t u

theorem inertiaColumn_diff (u : A) (g t : G) :
    inertiaColumn A a σ u (g * t) - A.ρ g (inertiaColumn A a σ u t) =
      a (g, t * σ) - a (g, t) := by
  have hc : A.ρ g (a (t, σ)) - a (g * t, σ) + a (g, t * σ) = a (g, t) :=
    sub_eq_zero.mp ((mem_cocycles₂_def (A := A) a).mp a.property g t σ)
  unfold inertiaColumn
  rw [map_sub, map_mul, Module.End.mul_apply, ← hc]
  abel

variable {M : Type v} [AddCommGroup M] {B : Type w} [AddCommGroup B]
  (ρ : Representation ℤ G M) (p : A →+ M →+ B)

section
variable [Fintype G]

/-- The torus expression built from the column at `σ` and the orbit of `b`. -/
def inertiaLift (u : A) (b : M) : B := ∑ t, p (inertiaColumn A a σ u t) (ρ t b)

/-- Subtract the translate from the lift. This order gives the difference
`σ⁻¹ b - b` used for the inverse of the lift. -/
theorem inertiaLift_diff (u : A) (b : M) (g : G) (f : B →+ B)
    (hf : ∀ z y, f (p z y) = p (A.ρ g z) (ρ g y)) :
    inertiaLift A a σ ρ p u b - f (inertiaLift A a σ ρ p u b) =
      ∑ t : G, p (a (g, t)) (ρ (g * t) (ρ σ⁻¹ b - b)) := by
  let L := fun t => p (inertiaColumn A a σ u t) (ρ t b)
  have he (t : G) : L (g * t) - f (L t) =
      p (a (g, t * σ)) (ρ (g * (t * σ)) (ρ σ⁻¹ b)) - p (a (g, t)) (ρ (g * t) b) := by
    dsimp only [L]
    rw [hf, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply (ρ (g * (t * σ))),
      ← map_mul, mul_assoc g, mul_inv_cancel_right, ← AddMonoidHom.sub_apply,
      ← map_sub, inertiaColumn_diff, map_sub, AddMonoidHom.sub_apply]
  change (∑ t, L t) - f (∑ t, L t) = _
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g) L, ← Finset.sum_sub_distrib]
  simp_rw [Equiv.coe_mulLeft, he]
  simp_rw [map_sub, Finset.sum_sub_distrib]
  exact congrArg (· - ∑ t : G, p (a (g, t)) (ρ (g * t) b))
    (Equiv.sum_comp (Equiv.mulRight σ) (fun t => p (a (g, t)) (ρ (g * t) (ρ σ⁻¹ b))))

theorem inertiaLift_fixed (u : A) (b : M) (hb : ρ σ⁻¹ b = b) (g : G) (f : B →+ B)
    (hf : ∀ z y, f (p z y) = p (A.ρ g z) (ρ g y)) :
    f (inertiaLift A a σ ρ p u b) = inertiaLift A a σ ρ p u b := by
  exact (sub_eq_zero.mp ((inertiaLift_diff A a σ ρ p u b g f hf).trans
    (by simp only [hb, sub_self, map_zero, Finset.sum_const_zero]))).symm

end

variable (H : Subgroup G) [Fintype H]

/-- The sum over a coset is the translate of the sum over the subgroup. -/
theorem inertiaColumn_coset (hσ : σ ∈ H) (u : A) (g : G) :
    (∑ t : H, inertiaColumn A a σ u (g * t.val)) =
      A.ρ g (∑ t : H, inertiaColumn A a σ u t.val) := by
  rw [map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [inertiaColumn_diff]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.mulRight (⟨σ, hσ⟩ : H)) (fun t => a (g, t.val))

theorem inertiaColumn_fixed (hσ : σ ∈ H) (u : A) (g : H) :
    A.ρ g.val (∑ t : H, inertiaColumn A a σ u t.val) =
      ∑ t : H, inertiaColumn A a σ u t.val := by
  rw [← inertiaColumn_coset A a σ H hσ]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun t => inertiaColumn A a σ u t.val)

private def cosetFiber (g : G) : H ≃ {t : G // (t : G ⧸ H) = g} where
  toFun t := ⟨g * t, (QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using t.2)).symm⟩
  invFun t := ⟨g⁻¹ * t, QuotientGroup.eq.mp t.2.symm⟩
  left_inv t := Subtype.ext (inv_mul_cancel_left g t.1)
  right_inv t := Subtype.ext (mul_inv_cancel_left g t.1)

/-- Integrality of the lift for the pinned action. It suffices to control one
subgroup sum, even if individual column entries are nonintegral. -/
theorem inertiaLift_mem [Fintype G] (hσ : σ ∈ H) (u : A) (b : M)
    (hb : ∀ t : H, ρ t.val b = b) (U : AddSubgroup A) (V : AddSubgroup B)
    (hU : ∀ g z, z ∈ U → A.ρ g z ∈ U) (hp : ∀ z y, z ∈ U → p z y ∈ V)
    (hu : (∑ t : H, inertiaColumn A a σ u t.val) ∈ U) : inertiaLift A a σ ρ p u b ∈ V := by
  classical
  let L := fun t => p (inertiaColumn A a σ u t) (ρ t b)
  change (∑ t, L t) ∈ V
  rw [← Fintype.sum_fiberwise (fun t : G => (t : G ⧸ H)) L]
  apply V.sum_mem
  intro q _
  induction q using QuotientGroup.induction_on with
  | _ g =>
    rw [← Equiv.sum_comp (cosetFiber H g) (fun v => L v.val)]
    change (∑ t : H, p (inertiaColumn A a σ u (g * t.val)) (ρ (g * t.val) b)) ∈ V
    have ht (t : H) : ρ (g * t.val) b = ρ g b := by rw [map_mul, Module.End.mul_apply, hb]
    simp_rw [ht]
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, inertiaColumn_coset A a σ H hσ]
    exact hp _ _ (hU g _ hu)

end Langlands.Endoscopy.Weighted
