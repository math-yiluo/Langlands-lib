import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus

/-! # Lifting exponentials of a compact linear group through a Lie algebra representation -/

noncomputable section
open NormedSpace Set Filter Topology
set_option autoImplicit false
namespace Langlands.LinearLieGroup

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {K : Subgroup Aˣ} {q : LinearMap.BilinForm ℝ A} {d : A →ₗ[ℝ] B}

/-- A real linear map that preserves brackets on the Lie algebra of the subgroup. -/
def PreservesLieBracketOn (K : Subgroup Aˣ) (d : A →ₗ[ℝ] B) : Prop :=
  ∀ X ∈ lieAlgebra K, ∀ Y ∈ lieAlgebra K, d (X * Y - Y * X) = d X * d Y - d Y * d X

namespace PreservesLieBracketOn

variable (hd : PreservesLieBracketOn K d) (hc : IsCompact (K : Set Aˣ))
local notation "L" => lieSubmodule K hc.isClosed

include hd in
theorem conj_exp {X Y : A} (hX : X ∈ L) (hY : Y ∈ L) :
    d (↑(expUnit A X) * Y * ↑(expUnit A X)⁻¹) =
      ↑(expUnit B (d X)) * d Y * ↑(expUnit B (d X))⁻¹ := by
  let f (t : ℝ) := exp (t • X) * Y * exp (t • -X)
  have hf (t : ℝ) : HasDerivAt f (X * f t - f t * X) t := by
    have h₁ := (hasDerivAt_exp_smul_const' X t).mul_const Y
    have h₂ := hasDerivAt_exp_smul_const (-X) t
    simpa only [f, ← mul_assoc, mul_neg, sub_eq_add_neg] using h₁.fun_mul h₂
  let v (t : ℝ) := exp (t • -d X) * d (f t) * exp (t • d X)
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have hm : f t ∈ L := by
      simpa only [f, coe_expUnit, coe_expUnit_inv, smul_neg] using
        conj_mem_lieSubmodule hc.isClosed (hX t) hY
    have h₁ := hasDerivAt_exp_smul_const (-d X) t
    have h₂ : HasDerivAt (fun s => d (f s)) (d (X * f t - f t * X)) t :=
      d.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hf t)
    have h₃ := hasDerivAt_exp_smul_const' (d X) t
    rw [hd X hX _ hm] at h₂
    convert (h₁.fun_mul h₂).fun_mul h₃ using 1
    noncomm_ring
  have he := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv) 1 0
  let u := expUnit B (d X)
  have h : (↑u⁻¹ : B) * d (↑(expUnit A X) * Y * ↑(expUnit A X)⁻¹) * ↑u = d Y := by
    simpa only [u, v, f, zero_smul, one_smul, coe_expUnit, coe_expUnit_inv,
      exp_zero, one_mul, mul_one] using he
  rw [← h]
  change _ = (u : B) * _ * ↑u⁻¹
  simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]

omit [FiniteDimensional ℝ A] [CompleteSpace B] in
include hd in
theorem map_commute {X Y : A} (hX : X ∈ L) (hY : Y ∈ L) (h : Commute X Y) :
    Commute (d X) (d Y) := by
  apply sub_eq_zero.mp
  rw [← hd X hX Y hY, h.eq, sub_self, map_zero]

include hd in
theorem exp_map_commute {X Y : A} (hX : X ∈ L) (hY : Y ∈ L)
    (h : Commute (exp X) Y) : Commute (exp (d X)) (d Y) := by
  have he := hd.conj_exp hc hX hY
  have heq : (expUnit A X : A) * Y = Y * ↑(expUnit A X) := h.eq
  rw [heq, mul_assoc, Units.mul_inv, mul_one] at he
  have h' := congrArg (· * (expUnit B (d X) : B)) he.symm
  rw [mul_assoc, Units.inv_mul, mul_one] at h'
  exact h'

include hd in
theorem lift_period (hq : IsInvariantPositiveForm K q) (hconn : IsConnected (K : Set Aˣ))
    {T : Submodule ℝ A} (hT : IsMaximalCommutative L T)
    (hp : ∀ X ∈ T, expUnit A X = 1 → expUnit B (d X) = 1)
    {X : A} (hX : X ∈ L) (he : expUnit A X = 1) : expUnit B (d X) = 1 := by
  obtain ⟨u, hu, hut⟩ := exists_conj_mem_of_isCompact hq le_rfl hc hT hX
  obtain ⟨Z, hZ, rfl⟩ := subset_expUnit_image_of_isCompact hq le_rfl hc hconn hu
  have h := hp _ hut (by rw [expUnit_conj, he, mul_one, mul_inv_cancel])
  rw [hd.conj_exp hc hZ hX, expUnit_conj] at h
  have heq := congrArg (fun a => (expUnit B (d Z))⁻¹ * a * expUnit B (d Z)) h
  simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right, mul_one] using heq

/-- In a compact centralizer one can move one Lie algebra element to commute with another. -/
theorem exists_conj_commuting (hq : IsInvariantPositiveForm K q)
    {X Y : A} (hX : X ∈ L) (hY : Y ∈ L) (h : Commute (exp X) Y) :
    ∃ Z ∈ L, Commute (exp X) Z ∧ Commute (↑(expUnit A Z) * X * ↑(expUnit A Z)⁻¹) Y := by
  let g := expUnit A X
  let H := identityComponent (K ⊓ Subgroup.centralizer {g})
  have hHK : H ≤ K := (identityComponent_le _).trans inf_le_left
  have hH : IsCompact (H : Set Aˣ) := hc.of_isClosed_subset
    (isClosed_identityComponent (isClosed_inf_centralizer hc.isClosed g)) hHK
  have hmem {W : A} (hW : W ∈ L) (hw : Commute (g : A) W) : W ∈ lieSubmodule H hH.isClosed := by
    refine expUnit_smul_mem_identityComponent (fun s => Subgroup.mem_inf.mpr ⟨hW s, ?_⟩)
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply Units.ext
    exact (hw.smul_right s).exp_right.symm.eq
  obtain ⟨T, hT⟩ := exists_isMaximalCommutative (lieSubmodule H hH.isClosed)
  obtain ⟨u, hu, hx⟩ := exists_conj_mem_of_isCompact hq hHK hH hT
    (hmem hX (Commute.refl X).exp_left)
  obtain ⟨v, hv, hy⟩ := exists_conj_mem_of_isCompact hq hHK hH hT (hmem hY h)
  obtain ⟨Z, hZ, hze⟩ := subset_expUnit_image_of_isCompact hq hHK hH (isConnected_identityComponent _)
    (H.mul_mem (H.inv_mem hv) hu)
  refine ⟨Z, fun t => hHK (hZ t), ?_, ?_⟩
  · apply commute_of_forall_commute_exp
    intro t
    have he := Subgroup.mem_centralizer_singleton_iff.mp
      (Subgroup.mem_inf.mp (identityComponent_le _ (hZ t))).2
    exact (congrArg Units.val he).symm
  · rw [hze]
    have he := congrArg (fun a : A => (↑v⁻¹ : A) * a * ↑v) (hT.commute _ hx _ hy).eq
    change _ * Y = Y * _
    simp only [Units.val_mul, mul_inv_rev, inv_inv]
    simpa only [← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_left,
      Units.inv_mul_cancel_right, Units.mul_inv_cancel_right] using he

private theorem exp_conj_fixed {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {X Z : R} (h : Commute (exp X) Z) :
    expUnit R (↑(expUnit R Z) * X * ↑(expUnit R Z)⁻¹) = expUnit R X := by
  have he : expUnit R Z * expUnit R X = expUnit R X * expUnit R Z :=
    Units.ext h.exp_right.symm.eq
  rw [expUnit_conj, he, mul_inv_cancel_right]

include hd in
/-- The product with an exponential in the centralizer admits a common logarithm
in the source and after applying the Lie algebra map. -/
theorem exists_log_mul (hq : IsInvariantPositiveForm K q)
    {X Y : A} (hX : X ∈ L) (hY : Y ∈ L) (h : Commute (exp X) Y) :
    ∃ V ∈ L, expUnit A V = expUnit A X * expUnit A Y ∧
      expUnit B (d V) = expUnit B (d X) * expUnit B (d Y) := by
  obtain ⟨Z, hZ, hcZ, hcY⟩ := exists_conj_commuting hc hq hX hY h
  have hW := conj_mem_lieSubmodule hc.isClosed (expUnit_mem_of_mem_lieSubmodule hc.isClosed hZ) hX
  refine ⟨_, (L).add_mem hW hY, ?_, ?_⟩
  · rw [expUnit_add_of_commute hcY, exp_conj_fixed hcZ]
  · rw [map_add, expUnit_add_of_commute (hd.map_commute hc hW hY hcY), hd.conj_exp hc hZ hX,
      exp_conj_fixed (hd.exp_map_commute hc hX hZ hcZ)]

variable (hq : IsInvariantPositiveForm K q) (hconn : IsConnected (K : Set Aˣ))
  {T : Submodule ℝ A} (hT : IsMaximalCommutative (lieSubmodule K hc.isClosed) T)
  (hp : ∀ X ∈ T, expUnit A X = 1 → expUnit B (d X) = 1)

include hd hq hconn hT hp in
theorem exp_map_eq_of_exp_eq {X Y : A} (hX : X ∈ L) (hY : Y ∈ L)
    (he : expUnit A X = expUnit A Y) : expUnit B (d X) = expUnit B (d Y) := by
  have h : Commute (exp X) (-Y) := by
    rw [show exp X = exp Y from congrArg Units.val he]
    exact (Commute.refl Y).exp_left.neg_right
  obtain ⟨V, hV, heV, hdV⟩ := hd.exists_log_mul hc hq hX ((L).neg_mem hY) h
  have hpV := hd.lift_period hc hq hconn hT hp hV (by
    rw [heV, he, show expUnit A (-Y) = (expUnit A Y)⁻¹ from Units.ext rfl, mul_inv_cancel])
  rw [hdV, map_neg, show expUnit B (-d Y) = (expUnit B (d Y))⁻¹ from Units.ext rfl] at hpV
  exact mul_inv_eq_one.mp hpV

include hd hq hconn hT hp in
/-- Factor the lifted exponential through the group exponential. -/
theorem exists_exp_lift :
    ∃ F : Aˣ → Bˣ, ∀ X ∈ L, F (expUnit A X) = expUnit B (d X) := by
  classical
  let P (g : Aˣ) := ∃ X ∈ L, expUnit A X = g
  refine ⟨fun g => if h : P g then expUnit B (d h.choose) else 1, fun X hX => ?_⟩
  have he : P (expUnit A X) := ⟨X, hX, rfl⟩
  simp only [dite_eq_left he]
  exact hd.exp_map_eq_of_exp_eq hc hq hconn hT hp he.choose_spec.1 hX he.choose_spec.2

end PreservesLieBracketOn
end Langlands.LinearLieGroup
