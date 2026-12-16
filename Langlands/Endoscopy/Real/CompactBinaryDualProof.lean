import Langlands.Endoscopy.Real.CompactBinaryDualStatement

/-! # Dual hypercohomology of the compact binary group -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil SemidirectProduct

namespace CompactBinary.Dual

private theorem act_fixed (w : RealWeil) (u : fixed) : act w u.val = u.val := by
  have hu : u.val ^ 2 = 1 := u.property
  rw [sq] at hu
  simp [act_apply, inv_eq_of_mul_eq_one_right hu]

/-- If the sign is trivial, a square root of the second coordinate realizes
both coordinates of the cycle as a boundary. -/
private theorem sign_injective : Function.Injective sign := by
  apply (injective_iff_map_eq_one sign).mpr
  intro x
  refine QuotientGroup.induction_on x fun p hp => ?_
  have hj : p.val.1 j * p.val.2 = 1 := congrArg Subtype.val hp
  obtain ⟨g, hg⟩ := complex_square p.val.2
  change classOf p = classOf 1
  rw [classOf_eq, div_one]
  refine ⟨g, Subtype.ext (Prod.ext ?_ ((sq g).trans hg))⟩
  funext w
  change act w g / g = p.val.1 w
  rw [act_apply, cocycle_eq, ← inv_eq_of_mul_eq_one_left hj, ← hg]
  split
  · rw [div_eq_mul_inv, mul_inv]
  · rw [div_eq_mul_inv, mul_inv_cancel]

private theorem sign_surjective : Function.Surjective sign := by
  intro u
  have hc : ((fun _ : RealWeil => (1 : ℂˣ)), u.val) ∈ cycles := by
    constructor
    · intro w v
      simp
    · intro w
      simp [act_fixed]
  exact ⟨classOf ⟨_, hc⟩, Subtype.ext (one_mul _)⟩

variable {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (e : ℂˣ ≃* dual 0)
  (φ : OrthogonalSection 0 χ)

/-- Translating an intertwiner by a fixed point multiplies its sign by that point. -/
private theorem translate (s : Outer φ) (u : fixed) :
    ∃ t : Outer φ, sign (aZero e φ hj t) = sign (aZero e φ hj s) * u := by
  have ht : φ.Intertwines φ (s.val * e u.val) (-1) := by
    intro w
    have hw : EvenOrthogonal.twist 0 χ w (e u.val) = e u.val := by
      apply e.symm.injective
      rw [act_chart hj, e.symm_apply_apply, act_fixed]
    rw [map_mul, hw, ← mul_assoc (φ.val w).left, ← s.property w,
      mul_assoc, mul_assoc, commute (e u.val)]
  refine ⟨⟨_, ht⟩, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, aZero_sign, aZero_sign]
  change _ * e.symm (s.val * e u.val) = _
  rw [map_mul, e.symm_apply_apply, mul_assoc]

private theorem aZero_bijective (hs : φ.Stable) : Function.Bijective (aZero e φ hj) := by
  constructor
  · intro s t h
    have he : (sign (aZero e φ hj s)).val = (sign (aZero e φ hj t)).val :=
      congrArg (fun x => (sign x).val) h
    rw [aZero_sign, aZero_sign] at he
    exact Subtype.ext (e.symm.injective (mul_left_cancel he))
  · intro x
    obtain ⟨a, ha⟩ := hs
    let s : Outer φ := ⟨a, ha⟩
    obtain ⟨t, ht⟩ := translate hj e φ s (sign x / sign (aZero e φ hj s))
    exact ⟨t, sign_injective (ht.trans (by rw [mul_comm, div_mul_cancel]))⟩

end CompactBinary.Dual

open CompactBinary CompactBinary.Dual

/-- The two bijections in the compact binary case and their compatibility
with every conjugation to the canonical splitting. -/
theorem compactBinaryDual : CompactBinaryDualStatement := by
  refine ⟨⟨sign_injective, sign_surjective⟩, ?_⟩
  intro χ hj e φ hs
  refine ⟨aZero_bijective hj e φ hs, ?_⟩
  intro h hh s
  have hJ := congrArg SemidirectProduct.left (hh j)
  change h * EvenOrthogonal.twist 0 χ 1 (φ.val j).left = 1 * dualAction 0 (χ j) h at hJ
  rw [map_one, MulAut.one_apply, one_mul, hj, inversion] at hJ
  have hsquare : (φ.val j).left⁻¹ = h * h := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_assoc, hJ, mul_inv_cancel]
  rw [aZero_sign, map_mul, map_inv, discrepancy, e.apply_symm_apply, e.apply_symm_apply,
    hsquare, inversion, inv_inv, mul_assoc, mul_assoc, commute h s.val]

end Langlands.Endoscopy.Real
