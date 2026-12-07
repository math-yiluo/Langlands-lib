import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Mathlib.Tactic.NoncommRing

/-! # Tangent vectors and Cayley points through a central exchange splitting -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution.CentralExchangeSplitting

variable {S : Type*} {B : Type*} [Field S] [Ring B] [Algebra S B]
variable {Q : Type*} [Ring Q] [Algebra S Q]
variable {τ : AlgebraInvolution S B} (P : CentralExchangeSplitting τ Q)

local notation "e" => P.idempotent
local notation "π" => P.projection
local notation "ψ" => P.lift

omit [Algebra S Q] in
/-- The involution fixes scalars. -/
theorem involution_algebraMap (s : S) : τ (algebraMap S B s) = algebraMap S B s := by
  rw [Algebra.algebraMap_eq_smul_one, τ.apply_smul, τ.map_one]

omit [Algebra S Q] in
/-- Every element is the sum of its two components, each read off in `Q`. -/
theorem eq_lift_add_involution_lift (b : B) : b = ψ (π b) + τ (ψ (π (τ b))) := by
  rw [P.lift_projection, P.lift_projection, τ.map_mul, τ.apply_apply, P.involution_idempotent,
    mul_sub, mul_one, P.idempotent_mul_comm b]
  abel

omit [Algebra S Q] in
/-- Two elements with the same images under `π` and `π ∘ τ` are equal. -/
theorem eq_of_projection_eq {b b' : B} (h1 : π b = π b') (h2 : π (τ b) = π (τ b')) : b = b' := by
  rw [P.eq_lift_add_involution_lift b, P.eq_lift_add_involution_lift b', h1, h2]

omit [Algebra S Q] in
/-- An element whose images under `π` and `π ∘ τ` are units is a unit. -/
theorem isUnit_of_projection {b : B} (h1 : IsUnit (π b)) (h2 : IsUnit (π (τ b))) : IsUnit b := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, hw⟩ := h2
  set c : B := ψ ↑u⁻¹ + τ (ψ ↑w⁻¹)
  have hb := P.eq_lift_add_involution_lift b
  rw [← hu, ← hw] at hb
  have hw' : τ (ψ (w : Q)) * τ (ψ ↑w⁻¹) = 1 - e := by
    simpa using P.involution_lift_units_inv_mul w⁻¹
  have hu' : ψ ↑u⁻¹ * ψ (u : Q) = e := by
    simpa using P.lift_units_mul_inv u⁻¹
  have hbc : b * c = 1 := by
    rw [hb]
    simp only [c, add_mul, mul_add, P.lift_units_mul_inv, P.lift_mul_involution_lift,
      P.involution_lift_mul_lift, add_zero, zero_add, hw']
    exact add_sub_cancel _ _
  have hcb : c * b = 1 := by
    rw [hb]
    simp only [c, add_mul, mul_add, hu', P.lift_mul_involution_lift,
      P.involution_lift_mul_lift, add_zero, zero_add, P.involution_lift_units_inv_mul]
    exact add_sub_cancel _ _
  exact ⟨⟨b, c, hbc, hcb⟩, rfl⟩

/-- The projection is linear over the scalars when it maps scalars to scalars. -/
theorem projection_smul (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s) (s : S) (b : B) :
    π (s • b) = s • π b := by
  rw [Algebra.smul_def, _root_.map_mul, hπ, ← Algebra.smul_def]

omit [Algebra S Q] in
/-- The section is additive. -/
theorem lift_add (x y : Q) : ψ (x + y) = ψ x + ψ y := by
  conv_lhs => rw [← P.projection_lift x, ← P.projection_lift y, ← _root_.map_add]
  rw [P.lift_projection, mul_add, P.idempotent_mul_lift, P.idempotent_mul_lift]

/-- The half Cayley vector `(Z - t/2)/2` of a tangent vector `(Z, t)`. -/
def halfVector (z : B × S) : B := (2⁻¹ : S) • (z.1 - algebraMap S B (z.2 / 2))

/-- For a tangent vector, `τ` negates the half Cayley vector. -/
theorem involution_halfVector [CharZero S] {z : B × S} (hz : z.1 + τ z.1 = algebraMap S B z.2) :
    τ (halfVector z) = -halfVector z := by
  have hτ : τ z.1 = algebraMap S B z.2 - z.1 := eq_sub_of_add_eq' hz
  have h2 : algebraMap S B z.2 = algebraMap S B (z.2 / 2) + algebraMap S B (z.2 / 2) := by
    rw [← _root_.map_add, add_halves]
  rw [halfVector, τ.apply_smul, _root_.map_sub, hτ, involution_algebraMap, h2, ← smul_neg]
  congr 1
  abel

/-- The projection of the half Cayley vector. -/
theorem projection_halfVector (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    (z : B × S) : π (halfVector z) = (2⁻¹ : S) • (π z.1 - algebraMap S Q (z.2 / 2)) := by
  rw [halfVector, P.projection_smul hπ, _root_.map_sub, hπ]

/-- **Projection of a Cayley point.** If a similitude `g` satisfies the Cayley equation
`g (1 - Y) = (1 + t/2)(1 + Y)` for the half vector `Y` of `z`, then its projection satisfies the
same equation in `Q`. -/
theorem projection_cayley_eq (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    (z : B × S) (g : B) (hg : g * (1 - halfVector z) = (1 + z.2 / 2) • (1 + halfVector z)) :
    π g * (1 - π (halfVector z)) = (1 + z.2 / 2) • (1 + π (halfVector z)) := by
  have h := congrArg π hg
  rwa [_root_.map_mul, _root_.map_sub, _root_.map_one, P.projection_smul hπ, _root_.map_add,
    _root_.map_one] at h

/-- **Existence of Cayley points.** Let `z = (Z, t)` be a tangent vector of the similitude group,
`Z + τ Z = t`, with half vector `Y`. If `1 - π Y` and `1 + π Y` are units of `Q` and
`1 + t/2 ≠ 0`, then `1 - Y` is a unit and some similitude `g` with multiplier `(1 + t/2)²`
satisfies `g (1 - Y) = (1 + t/2)(1 + Y)`. -/
theorem exists_similitude_cayley [CharZero S] (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    {z : B × S} (hz : z.1 + τ z.1 = algebraMap S B z.2)
    (h1 : IsUnit (1 - π (halfVector z))) (h2 : IsUnit (1 + π (halfVector z)))
    (ht : 1 + z.2 / 2 ≠ 0) :
    ∃ g : τ.similitudes, IsUnit (1 - halfVector z) ∧
      (g.1.1 : B) * (1 - halfVector z) = (1 + z.2 / 2) • (1 + halfVector z) ∧
      (g.1.2 : S) = (1 + z.2 / 2) ^ 2 := by
  set Y := halfVector z
  set s : S := 1 + z.2 / 2
  have hτY : τ Y = -Y := involution_halfVector hz
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc⟩ := h2
  have hs : IsUnit s := isUnit_iff_ne_zero.2 ht
  -- the unit `q = s (1 + π Y)(1 - π Y)⁻¹` of `Q`
  set q : Qˣ := Units.map (algebraMap S Q).toMonoidHom hs.unit * c * a⁻¹
  set ν : Sˣ := hs.unit ^ 2
  have hg1 : (P.similitudesEquiv (P.similitudesEquiv.symm (q, ν))).1 = q := by
    rw [MulEquiv.apply_symm_apply]
  have hπg : π ((P.similitudesEquiv.symm (q, ν)).1.1 : B) = q := by
    rw [← P.similitudesEquiv_fst_val, hg1]
  have hπτg : π (τ ((P.similitudesEquiv.symm (q, ν)).1.1 : B)) = (ν : S) • (↑q⁻¹ : Q) := by
    rw [P.similitudesEquiv_symm_val, _root_.map_add, τ.apply_smul, τ.apply_apply,
      _root_.map_add, P.projection_involution_lift, zero_add, P.projection_smul hπ,
      P.projection_lift]
  have hca : (c : Q) * a = a * c := by rw [hc, ha]; noncomm_ring
  have hq : (q : Q) = s • ((c : Q) * ↑a⁻¹) := by
    simp only [q, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, IsUnit.unit_spec]
    rw [Algebra.smul_def, mul_assoc]
  have hqinv : (↑q⁻¹ : Q) = s⁻¹ • ((a : Q) * ↑c⁻¹) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hq, smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul, mul_assoc, ← mul_assoc (↑a⁻¹ : Q),
      Units.inv_mul, one_mul, Units.mul_inv]
  have hU : IsUnit (1 - Y) := by
    refine P.isUnit_of_projection ?_ ?_
    · rw [_root_.map_sub, _root_.map_one, ← ha]; exact a.isUnit
    · rw [_root_.map_sub, τ.map_one, hτY, sub_neg_eq_add, _root_.map_add, _root_.map_one, ← hc]
      exact c.isUnit
  have hE : ((P.similitudesEquiv.symm (q, ν)).1.1 : B) * (1 - Y) = s • (1 + Y) := by
    refine P.eq_of_projection_eq ?_ ?_
    · rw [_root_.map_mul, hπg, _root_.map_sub, _root_.map_one, ← ha, P.projection_smul hπ,
        _root_.map_add, _root_.map_one, ← hc, hq, smul_mul_assoc, mul_assoc, Units.inv_mul,
        mul_one]
    · have hl : π (τ (((P.similitudesEquiv.symm (q, ν)).1.1 : B) * (1 - Y))) =
          (c : Q) * ((ν : S) • (↑q⁻¹ : Q)) := by
        rw [τ.map_mul, _root_.map_mul, hπτg, _root_.map_sub, τ.map_one, hτY, sub_neg_eq_add,
          _root_.map_add, _root_.map_one, ← hc]
      have hr : π (τ (s • (1 + Y))) = s • (a : Q) := by
        rw [τ.apply_smul, P.projection_smul hπ, _root_.map_add, τ.map_one, hτY, _root_.map_add,
          _root_.map_one, _root_.map_neg, ← sub_eq_add_neg, ← ha]
      rw [hl, hr, hqinv, mul_smul_comm, mul_smul_comm, smul_smul, ← mul_assoc, hca, mul_assoc,
        Units.mul_inv, mul_one]
      congr 1
      simp only [ν, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      rw [pow_two, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  have hM : ((P.similitudesEquiv.symm (q, ν)).1.2 : S) = s ^ 2 := by
    change ((τ.multiplier (P.similitudesEquiv.symm (q, ν)) : Sˣ) : S) = _
    rw [P.similitudesEquiv_symm_multiplier]
    simp [ν]
  exact ⟨P.similitudesEquiv.symm (q, ν), hU, hE, hM⟩

/-- The projection of `τ Z` for a tangent vector `(Z, t)`. -/
theorem projection_involution_of_tangent (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    {z : B × S} (hz : z.1 + τ z.1 = algebraMap S B z.2) :
    π (τ z.1) = algebraMap S Q z.2 - π z.1 := by
  rw [eq_sub_of_add_eq' hz, _root_.map_sub, hπ]

/-- **Tangent vectors are determined in `Q`.** Two tangent vectors with the same projection and
the same scalar coordinate are equal. -/
theorem tangent_eq_of_projection_eq (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    {z z' : B × S} (hz : z.1 + τ z.1 = algebraMap S B z.2)
    (hz' : z'.1 + τ z'.1 = algebraMap S B z'.2) (h1 : π z.1 = π z'.1) (h2 : z.2 = z'.2) :
    z = z' := by
  refine Prod.ext (P.eq_of_projection_eq h1 ?_) h2
  rw [P.projection_involution_of_tangent hπ hz, P.projection_involution_of_tangent hπ hz', h1, h2]

/-- The tangent vector with projection `q` and scalar coordinate `t`. -/
def tangentOfProjection (q : Q) (t : S) : B × S :=
  (ψ q + τ (ψ (algebraMap S Q t - q)), t)

/-- `tangentOfProjection q t` is a tangent vector. -/
theorem tangentOfProjection_tangent (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    (q : Q) (t : S) :
    (P.tangentOfProjection q t).1 + τ (P.tangentOfProjection q t).1 =
      algebraMap S B (P.tangentOfProjection q t).2 := by
  simp only [tangentOfProjection, _root_.map_add, τ.apply_apply]
  have h : ψ q + τ (ψ (algebraMap S Q t - q)) + (τ (ψ q) + ψ (algebraMap S Q t - q)) =
      ψ (algebraMap S Q t) + τ (ψ (algebraMap S Q t)) := by
    rw [show algebraMap S Q t = q + (algebraMap S Q t - q) by abel, P.lift_add, _root_.map_add]
    abel_nf
  rw [h, ← hπ, P.lift_projection, τ.map_mul, involution_algebraMap, P.involution_idempotent,
    mul_sub, mul_one, ← P.idempotent_mul_comm]
  abel

/-- The projection of `tangentOfProjection q t` is `q`. -/
theorem projection_tangentOfProjection (q : Q) (t : S) :
    π (P.tangentOfProjection q t).1 = q := by
  rw [tangentOfProjection, _root_.map_add, P.projection_lift, P.projection_involution_lift,
    add_zero]

/-- The projection of the inverse-free similitude relation. -/
theorem projection_mul_projection_involution
    (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s) (x : τ.similitudes) :
    π (x.1.1 : B) * π (τ (x.1.1 : B)) = algebraMap S Q (x.1.2 : S) := by
  rw [← _root_.map_mul, (τ.mem_similitudes_iff x.1).1 x.2, hπ]

/-- **Centralizers are read off in `Q`.** A tangent vector `(Z, t)` commutes with a similitude
`x` exactly when `π Z` commutes with `π x`. -/
theorem commute_iff_projection (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    (x : τ.similitudes) {z : B × S} (hz : z.1 + τ z.1 = algebraMap S B z.2) :
    (x.1.1 : B) * z.1 = z.1 * x.1.1 ↔ π (x.1.1 : B) * π z.1 = π z.1 * π x.1.1 := by
  constructor
  · intro h
    rw [← _root_.map_mul, h, _root_.map_mul]
  · intro h
    refine P.eq_of_projection_eq (by rw [_root_.map_mul, _root_.map_mul, h]) ?_
    -- `π (τ x) = ν (π x)⁻¹` commutes with `π Z` and with scalars
    set X : Q := π (x.1.1 : B)
    set Xτ : Q := π (τ (x.1.1 : B))
    have hX : X * Xτ = algebraMap S Q (x.1.2 : S) := P.projection_mul_projection_involution hπ x
    have hXu : IsUnit X := (Units.map P.projection.toMonoidHom x.1.1).isUnit
    have hXτ : Xτ = (x.1.2 : S) • Ring.inverse X := by
      have := congrArg (Ring.inverse X * ·) hX
      simp only [← mul_assoc, Ring.inverse_mul_cancel _ hXu, one_mul] at this
      rw [this, Algebra.smul_def, Algebra.commutes]
    have hcomm : Xτ * π z.1 = π z.1 * Xτ := by
      have hinv : Ring.inverse X * π z.1 = π z.1 * Ring.inverse X := by
        have h' := congrArg (fun y => Ring.inverse X * y * Ring.inverse X) h
        simp only [mul_assoc, Ring.mul_inverse_cancel _ hXu, mul_one] at h'
        simp only [← mul_assoc, Ring.inverse_mul_cancel _ hXu, one_mul] at h'
        exact h'.symm
      rw [hXτ, smul_mul_assoc, hinv, mul_smul_comm]
    rw [τ.map_mul, τ.map_mul, _root_.map_mul, _root_.map_mul,
      P.projection_involution_of_tangent hπ hz]
    change (algebraMap S Q z.2 - π z.1) * Xτ = Xτ * (algebraMap S Q z.2 - π z.1)
    rw [sub_mul, mul_sub, hcomm, Algebra.commutes]

end Langlands.Shimura.AlgebraInvolution.CentralExchangeSplitting
