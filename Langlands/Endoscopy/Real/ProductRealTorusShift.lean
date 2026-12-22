import Langlands.Endoscopy.Real.ProductRealTorusBasis
import Langlands.Endoscopy.Real.RealTorusLiftStatement

/-! # Compact torus cocycles as elliptic sections and the chamber order -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.TorusCocycle

open Weil.Archimedean
open EvenOrthogonal (Half)

variable {s : Shape} {m : ℕ} (c d : TorusCocycle s) (E : Half m ≃ Index s)

/-- Realize the cocycle in the elliptic L-group with the planes indexed by `Half m`. -/
def elliptic (c : TorusCocycle s) (E : Half m ≃ Index s) : RealWeil →* EllipticLGroup m where
  toFun w := ⟨fun i => (c.coord (E i)).val w,w⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    exact map_one (c.coord (E i)).res
  map_mul' u v := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    change (c.coord (E i)).val (u * v) = (c.coord (E i)).val u *
      ellipticAction m u (fun j => (c.coord (E j)).val v) i
    rw [CircleCocycle.mul, ellipticAction_apply]
    cases u.parity <;> rfl

theorem elliptic_continuous : Continuous (fun w => (c.elliptic E w).left) :=
  continuous_pi fun i => (c.coord (E i)).continuous

private theorem elliptic_inl_iff (t : EllipticDual m) (w : RealWeil) :
    SemidirectProduct.inl t * d.elliptic E w = c.elliptic E w * SemidirectProduct.inl t ↔
    ∀ i, (c.coord (E i)).val w = (if w.parity then t i ^ 2 else 1) * (d.coord (E i)).val w := by
  have hr : (SemidirectProduct.inl t * d.elliptic E w).right =
      (c.elliptic E w * SemidirectProduct.inl t).right := (one_mul w).trans (mul_one w).symm
  rw [show ∀ a b : EllipticLGroup m, a.right = b.right → (a = b ↔ a.left = b.left)
    from fun a b h => ⟨fun he => congrArg SemidirectProduct.left he, fun he =>
      SemidirectProduct.ext he h⟩, funext_iff]
  · apply forall_congr'
    intro i
    change t i * (d.coord (E i)).val w =
      (c.coord (E i)).val w * ellipticAction m w t i ↔ _
    rw [ellipticAction_apply]
    cases w.parity
    · simp [eq_comm, mul_comm]
    · change t i * (d.coord (E i)).val w = (c.coord (E i)).val w * (t i)⁻¹ ↔
        (c.coord (E i)).val w = t i ^ 2 * (d.coord (E i)).val w
      rw [eq_mul_inv_iff_mul_eq, sq, mul_right_comm, eq_comm]
  · exact hr

theorem cohomologous_iff_elliptic : c.Cohomologous d ↔
    ∃ t : EllipticDual m, ∀ w, SemidirectProduct.inl t * d.elliptic E w =
      c.elliptic E w * SemidirectProduct.inl t := by
  simp only [elliptic_inl_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u ∘ E,fun w i => hu (E i) w⟩
  · rintro ⟨t,ht⟩
    refine ⟨t ∘ E.symm,fun j w => ?_⟩
    obtain ⟨i,rfl⟩ := E.surjective j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ht w i

/-- Match the descending chamber with the ascending half-sum coordinates of the frame. -/
def chamberOrder (hn : s.NO = 2 * (m + 1)) : Half m ≃ Index s := by
  refine Equiv.ofBijective (fun i => ⟨torusRho m i,?_⟩) ?_
  · cases i <;> simp only [torusRho, stableWeight] <;> omega
  · rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j h
      have he : torusRho m i = torusRho m j := congrArg Fin.val h
      cases i <;> cases j <;> simp only [torusRho, stableWeight] at he <;> simp <;> omega
    · rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
      omega

variable (hn : s.NO = 2 * (m + 1))

theorem chamberOrder_rho (i : Half m) : rhoIndex (chamberOrder hn i) = torusRho m i := by
  change (((torusRho m i + s.NO % 2 : ℕ) : ℤ)) = _
  omega

theorem elliptic_ofCharacter (χ : Torus s →ₜ* ℂˣ) (w : RealWeil) (i : Half m) :
    ((ofCharacter χ).elliptic E w).left i = χ (axis (E i) (CircleCocycle.ratio w.complexPart)) := rfl

theorem elliptic_shifted {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    (ofWeights (stableExponent (chamberOrder hn) k)).elliptic (chamberOrder hn) = shiftedSection k := by
  apply MonoidHom.ext
  intro w
  refine SemidirectProduct.ext ?_ rfl
  funext i
  change torusBase (stableExponent (chamberOrder hn) k)
    (axis (chamberOrder hn i) (CircleCocycle.ratio w.complexPart)) =
    planeCharacter (stableWeight k i - torusRho m i) w.complexPart
  rw [torusBase_axis, stableExponent, Equiv.symm_apply_apply, chamberOrder_rho,
    ← Int.ofNat_sub (torusRho_le ha hp i), zpow_natCast, map_pow]
  rw [show Circle.toUnits (CircleCocycle.ratio w.complexPart) =
    w.complexPart / star w.complexPart from Units.ext rfl]
  rfl

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.TorusCocycle
