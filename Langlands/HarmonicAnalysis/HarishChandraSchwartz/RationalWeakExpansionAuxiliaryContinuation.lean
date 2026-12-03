import Langlands.Representation.Plancherel.RationalUnramifiedScalarContinuation
import Langlands.Representation.Plancherel.ActualCommonLeviRationalTensor
import Langlands.Representation.Plancherel.CompactIntertwiningComposition

/-! # Continuation of the dual identity of the auxiliary test vectors

Linear algebra for the passage from the auxiliary dual vector to a fixed finite family of dual
vectors, and the continuation of the resulting scalar identity from a nonempty open set of
unramified parameters to all parameters. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj

universe u uG uI

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Langlands.Plancherel Langlands.Plancherel.UnramifiedOperatorFamily

section Algebra

variable {Sp Sm : Type*} [AddCommGroup Sp] [Module ℂ Sp] [AddCommGroup Sm] [Module ℂ Sm]
  (βK : Sp →ₗ[ℂ] Sm →ₗ[ℂ] ℂ) {r : ℕ} (u : Fin r → Sp) (c : Fin r → Sp →ₗ[ℂ] ℂ)
  (b : Fin r → Sm) (e : Sp →ₗ[ℂ] Sp) (Lt : Sp →ₗ[ℂ] ℂ)

/-- **A represented functional through a projection with finite range.** Let `e` be a linear
map with `e s = ∑ⱼ cⱼ(s) uⱼ`, let `βK` be a pairing that is nondegenerate in its second
argument, and let `bⱼ` represent `cⱼ` for `βK`. If a vector `y` satisfies
`βK(s, y) = βK(e s, y)` and `mu' βK(e s, y) = mu Lt(e s)` for all `s`, with `mu' ≠ 0`, then
`y = ∑ⱼ (mu mu'⁻¹ Lt(uⱼ)) bⱼ`. -/
theorem eq_sum_of_projection_pairing
    (hβK : ∀ y : Sm, (∀ s, βK s y = 0) → y = 0)
    (he : ∀ s, e s = ∑ j, c j s • u j) (hb : ∀ j s, βK s (b j) = c j s)
    (mu mu' : ℂ) (hmu' : mu' ≠ 0) (y : Sm) (hy : ∀ s, βK s y = βK (e s) y)
    (hA : ∀ s, mu' * βK (e s) y = mu * Lt (e s)) :
    y = ∑ j, (mu * mu'⁻¹ * Lt (u j)) • b j := by
  rw [← sub_eq_zero]
  apply hβK
  intro s
  rw [map_sub, sub_eq_zero, hy s, map_sum]
  simp only [map_smul, hb, smul_eq_mul]
  have hL : Lt (e s) = ∑ j, c j s * Lt (u j) := by
    rw [he s, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h2 : βK (e s) y = mu'⁻¹ * (mu * Lt (e s)) := by
    rw [← hA s, ← mul_assoc, inv_mul_cancel₀ hmu', one_mul]
  rw [h2, hL, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The dual identity in a fixed finite family.** In the setting of
`eq_sum_of_projection_pairing`, let `Φ` be a linear form on the dual side with
`gam⁻¹ mu' Φ(y) = mu Lt(v)`, where `mu ≠ 0`. Then `gam⁻¹ ∑ⱼ Lt(uⱼ) Φ(bⱼ) = Lt(v)`. -/
theorem sum_dualIdentity_of_projection_pairing
    (hβK : ∀ y : Sm, (∀ s, βK s y = 0) → y = 0)
    (he : ∀ s, e s = ∑ j, c j s • u j) (hb : ∀ j s, βK s (b j) = c j s)
    (mu mu' gam : ℂ) (hmu : mu ≠ 0) (hmu' : mu' ≠ 0) (y : Sm) (hy : ∀ s, βK s y = βK (e s) y)
    (hA : ∀ s, mu' * βK (e s) y = mu * Lt (e s)) (Φ : Sm →ₗ[ℂ] ℂ) (v : Sp)
    (hΦ : gam⁻¹ * mu' * Φ y = mu * Lt v) :
    gam⁻¹ * ∑ j, Lt (u j) * Φ (b j) = Lt v := by
  rw [eq_sum_of_projection_pairing βK u c b e Lt hβK he hb mu mu' hmu' y hy hA, map_sum] at hΦ
  simp only [map_smul, smul_eq_mul] at hΦ
  have h : mu * (gam⁻¹ * ∑ j, Lt (u j) * Φ (b j)) = mu * Lt v := by
    rw [← hΦ]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show gam⁻¹ * mu' * (mu * mu'⁻¹ * Lt (u j) * Φ (b j)) =
        mu * (gam⁻¹ * (Lt (u j) * Φ (b j))) * (mu' * mu'⁻¹) by ring, mul_inv_cancel₀ hmu', mul_one]
  exact mul_left_cancel₀ hmu h

end Algebra

section Clearing

variable {Sp Sm Tp Tm : Type*} [AddCommGroup Sp] [Module ℂ Sp] [AddCommGroup Sm] [Module ℂ Sm]
  [AddCommGroup Tp] [Module ℂ Tp] [AddCommGroup Tm] [Module ℂ Tm]
  (β : Tp →ₗ[ℂ] Tm →ₗ[ℂ] ℂ) (τ : Tm) (a : ℂ) {r : ℕ} (u : Fin r → Sp) (b : Fin r → Sm)

/-- **Clearing the dual identity.** If `a ∑ⱼ β(Ap uⱼ, τ) β(Ap v, Am bⱼ) = β(Ap v, τ)` and
`Np = dp Ap`, `Nm = dm Am`, then
`a ∑ⱼ β(Np uⱼ, τ) β(Np v, Nm bⱼ) = dp dm β(Np v, τ)`. -/
theorem clearedDualIdentity_of_eq (Ap Np : Sp →ₗ[ℂ] Tp) (Am Nm : Sm →ₗ[ℂ] Tm) (dp dm : ℂ)
    (hNp : Np = dp • Ap) (hNm : Nm = dm • Am) (v : Sp)
    (h : a * ∑ j, β (Ap (u j)) τ * β (Ap v) (Am (b j)) = β (Ap v) τ) :
    a * ∑ j, β (Np (u j)) τ * β (Np v) (Nm (b j)) = dp * dm * β (Np v) τ := by
  subst hNp hNm
  have key : ∀ j, β ((dp • Ap) (u j)) τ * β ((dp • Ap) v) ((dm • Am) (b j)) =
      dp * dp * dm * (β (Ap (u j)) τ * β (Ap v) (Am (b j))) := by
    intro j
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring
  have key2 : β ((dp • Ap) v) τ = dp * β (Ap v) τ := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  simp only [key, key2, ← Finset.mul_sum]
  rw [mul_left_comm, h]
  ring

/-- **Dividing the cleared dual identity.** If
`a ∑ⱼ β(Np uⱼ, τ) β(Np v, Nm bⱼ) = dp dm β(Np v, τ)` with `dp ≠ 0` and `dm ≠ 0`, then
`P = dp⁻¹ Np` and `Q = dm⁻¹ Nm` satisfy `a ∑ⱼ β(P uⱼ, τ) β(P v, Q bⱼ) = β(P v, τ)`. -/
theorem dualIdentity_of_cleared (Np : Sp →ₗ[ℂ] Tp) (Nm : Sm →ₗ[ℂ] Tm) (dp dm : ℂ)
    (hdp : dp ≠ 0) (hdm : dm ≠ 0) (v : Sp)
    (h : a * ∑ j, β (Np (u j)) τ * β (Np v) (Nm (b j)) = dp * dm * β (Np v) τ) :
    a * ∑ j, β ((dp⁻¹ • Np) (u j)) τ * β ((dp⁻¹ • Np) v) ((dm⁻¹ • Nm) (b j)) =
      β ((dp⁻¹ • Np) v) τ := by
  have key : ∀ j, β ((dp⁻¹ • Np) (u j)) τ * β ((dp⁻¹ • Np) v) ((dm⁻¹ • Nm) (b j)) =
      dp⁻¹ * dp⁻¹ * dm⁻¹ * (β (Np (u j)) τ * β (Np v) (Nm (b j))) := by
    intro j
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring
  have key2 : β ((dp⁻¹ • Np) v) τ = dp⁻¹ * β (Np v) τ := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  simp only [key, key2, ← Finset.mul_sum]
  rw [mul_left_comm, h, show dp⁻¹ * dp⁻¹ * dm⁻¹ * (dp * dm * β (Np v) τ) =
      dp⁻¹ * β (Np v) τ * (dp * dp⁻¹) * (dm * dm⁻¹) by ring,
    mul_inv_cancel₀ hdp, mul_inv_cancel₀ hdm, mul_one, mul_one]

end Clearing

section Continuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (M : GroupScheme (Spec (CommRingCat.of F)))
  [TopologicalSpace (GroupScheme.rationalPoints M)]
  (hp : Continuous (rationalValuationImageProjection M))
  (hM : GroupScheme.IsConnectedReductive M)
  {Sp Sm Tp Tm : Type*} [AddCommGroup Sp] [Module ℂ Sp] [AddCommGroup Sm] [Module ℂ Sm]
  [AddCommGroup Tp] [Module ℂ Tp] [AddCommGroup Tm] [Module ℂ Tm]
  (β : Tp →ₗ[ℂ] Tm →ₗ[ℂ] ℂ) (τ : Tm) (a : ℂ) {r : ℕ} (u : Fin r → Sp) (b : Fin r → Sm)

set_option hygiene false in
local notation "X" => unramifiedCharacters (fun ψ => (rationalNormCharacters M ψ).toMul)

include hp hM in
/-- **Continuation of the cleared dual identity.** Let `Np`, `Nm` be polynomial operator
families and `dp`, `dm` regular functions on the unramified characters of a connected reductive
group `M`. If `a ∑ⱼ β(Np(y) uⱼ, τ) β(Np(y) v, Nm(y⁻¹) bⱼ) = dp(y) dm(y⁻¹) β(Np(y) v, τ)` for
every `y` in a nonempty open set `D`, then it holds for every `y`. -/
theorem clearedDualIdentity_continuation (Np : X → Sp →ₗ[ℂ] Tp) (Nm : X → Sm →ₗ[ℂ] Tm)
    (hNp : IsPolynomialOperatorOn Set.univ (fun y => Np y.val))
    (hNm : IsPolynomialOperatorOn Set.univ (fun y => Nm y.val))
    (dp dm : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters M ψ).toMul))
    {D : Set X} (hD : IsOpen D) (hDne : D.Nonempty) (v : Sp)
    (hid : ∀ y ∈ D, a * ∑ j, β (Np y (u j)) τ * β (Np y v) (Nm y⁻¹ (b j)) =
      dp.val y * dm.val y⁻¹ * β (Np y v) τ) (x : X) :
    a * ∑ j, β (Np x (u j)) τ * β (Np x v) (Nm x⁻¹ (b j)) =
      dp.val x * dm.val x⁻¹ * β (Np x v) τ := by
  have hNm' : IsPolynomialOperatorOn Set.univ (fun y : (Set.univ : Set X) => Nm y.val⁻¹) :=
    fun w => (hNm w).inversion
  have hsum : IsPolynomialOn Set.univ (fun y : (Set.univ : Set X) =>
      a * ∑ j, β (Np y.val (u j)) τ * β (Np y.val v) (Nm y.val⁻¹ (b j))) := by
    have hs : IsPolynomialOn Set.univ (fun y : (Set.univ : Set X) =>
        ∑ j ∈ Finset.univ, β (Np y.val (u j)) τ * β (Np y.val v) (Nm y.val⁻¹ (b j))) :=
      IsPolynomialOn.sum Finset.univ fun j _ =>
        ((hNp (u j)).linearMap (β.flip τ)).bilinear
          ((hNp v).bilinear (hNm' (b j)) β) (LinearMap.mul ℂ ℂ)
    exact hs.linearMap (a • LinearMap.id)
  have hdm : IsPolynomialOn Set.univ (fun y : (Set.univ : Set X) => dm.val y.val⁻¹ • (1 : ℂ)) :=
    ((isPolynomialOn_const (U := (Set.univ : Set X)) (1 : ℂ)).regular_smul dm).inversion
  have hrhs : IsPolynomialOn Set.univ (fun y : (Set.univ : Set X) =>
      dp.val y.val * dm.val y.val⁻¹ * β (Np y.val v) τ) := by
    have h1 := (((isPolynomialOn_const (U := (Set.univ : Set X)) (1 : ℂ)).regular_smul
      dp).bilinear hdm (LinearMap.mul ℂ ℂ)).bilinear ((hNp v).linearMap (β.flip τ))
      (LinearMap.mul ℂ ℂ)
    convert h1 using 2 with y
    simp only [LinearMap.mul_apply', smul_eq_mul, mul_one, LinearMap.flip_apply]
  have hz := rationalUnramifiedPolynomial_eq_zero_of_isOpen M hp hM hD hDne
    (Set.subset_univ D) _ (hsum.sub hrhs) (fun y hy => sub_eq_zero.mpr (hid y hy))
  exact sub_eq_zero.mp (hz ⟨x, Set.mem_univ x⟩)

end Continuation

end Langlands.HarishChandraSchwartz.WeakExpansion
