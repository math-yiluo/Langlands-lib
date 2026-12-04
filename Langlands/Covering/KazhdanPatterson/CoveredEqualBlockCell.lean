import Langlands.Representation.Shahidi.EqualBlockCell
import Langlands.Covering.KazhdanPatterson.CoveredBlockIwahori

/-! # The equal-block cell identity in a finite central cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (blockSum)
open Shahidi
open NormalizedTwoCocycle.Extension (projection)
open Multiplicative (ofAdd)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (hr : 0 < r)

local notation "M" => Matrix (Fin r) (Fin r) F
local notation "B" => twoBlocks r r hr hr

/-- The upper matrix coordinates lifted by the canonical radical section. -/
def kpUpperBlockLift : Multiplicative M →* σ.Extension :=
  (kpRadicalSection σ hn B).comp
    ((upperHom r r F).codRestrict _ (fun x => upper_mem_twoBlocks_unipotent hr x.toAdd))

private def lowerBlockHom : Multiplicative M →* GeneralLinear (r + r) F :=
  (MulAut.conj (blockWeyl r r F)).toMonoidHom.comp (intertwiningHom r r F)

/-- The lower matrix coordinates lifted by the canonical opposite radical section. -/
def kpLowerBlockLift : Multiplicative M →* σ.Extension :=
  (kpOppositeRadicalSection σ hn B).comp
    ((lowerBlockHom (F := F) (r := r)).codRestrict _
      (fun x => lower_mem_twoBlocks_oppositeUnipotent hr x.toAdd))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem projection_kpUpperBlockLift (X : M) :
    projection σ (kpUpperBlockLift σ hn hr (ofAdd X)) = upper r r F X :=
  projection_kpRadicalSection σ hn B _

@[simp]
theorem projection_kpLowerBlockLift (X : M) :
    projection σ (kpLowerBlockLift σ hn hr (ofAdd X)) = lower r r F X :=
  projection_kpOppositeRadicalSection σ hn B _

/-- The canonical signed block swap written as a product of the three lifted radical elements. -/
def kpSignedBlockWeyl : σ.Extension :=
  kpUpperBlockLift σ hn hr (ofAdd (-1)) * kpLowerBlockLift σ hn hr (ofAdd 1) *
    kpUpperBlockLift σ hn hr (ofAdd (-1))

@[simp]
theorem projection_kpSignedBlockWeyl :
    projection σ (kpSignedBlockWeyl σ hn hr) = signedBlockWeyl r F := by
  simp only [kpSignedBlockWeyl, signedBlockWeyl, map_mul, projection_kpUpperBlockLift,
    projection_kpLowerBlockLift]

include hn in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conjugate_matrix_lift (s t : Multiplicative M →* σ.Extension)
    (L : M →ₗ[F] M) (g : σ.Extension)
    (hg : ∀ X : M, projection σ (g * s (ofAdd X) * g⁻¹) = projection σ (t (ofAdd (L X))))
    (X : M) : g * s (ofAdd X) * g⁻¹ = t (ofAdd (L X)) := by
  have hpow (Y : M) : (ofAdd ((n : F)⁻¹ • Y)) ^ n = ofAdd Y := by
    rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, mul_inv_cancel₀ hn, one_smul]
  let Y := (n : F)⁻¹ • X
  have hY : (ofAdd Y) ^ n = ofAdd X := hpow X
  have hLY : (ofAdd (L Y)) ^ n = ofAdd (L X) := by simpa [Y, map_smul] using hpow (L X)
  calc
    g * s (ofAdd X) * g⁻¹ = (g * s (ofAdd Y) * g⁻¹) ^ n := by
      rw [conj_pow, ← map_pow, hY]
    _ = (t (ofAdd (L Y))) ^ n := pow_eq_of_map_eq_of_central_kernel n (projection σ)
      σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) (hg Y)
    _ = t (ofAdd (L X)) := by rw [← map_pow, hLY]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A lift of a diagonal element conjugates the lifted upper matrix coordinates. -/
theorem conj_kpUpperBlockLift (a b : GeneralLinear r F) (g : σ.Extension)
    (hg : projection σ g = blockSum (a, b)) (X : M) :
    g * kpUpperBlockLift σ hn hr (ofAdd X) * g⁻¹ =
      kpUpperBlockLift σ hn hr (ofAdd (a.val * X * (b⁻¹).val)) := by
  apply conjugate_matrix_lift σ hn _ _ (LinearMap.mulLeftRight F (a.val, (b⁻¹).val)) g _ X
  intro Y
  simp only [map_mul, map_inv, projection_kpUpperBlockLift, hg, LinearMap.mulLeftRight_apply]
  exact blockSum_conjugate_upper a b Y

/-- A lift of a diagonal element conjugates the lifted lower matrix coordinates. -/
theorem conj_kpLowerBlockLift (a b : GeneralLinear r F) (g : σ.Extension)
    (hg : projection σ g = blockSum (a, b)) (X : M) :
    g * kpLowerBlockLift σ hn hr (ofAdd X) * g⁻¹ =
      kpLowerBlockLift σ hn hr (ofAdd (b.val * X * (a⁻¹).val)) := by
  apply conjugate_matrix_lift σ hn _ _ (LinearMap.mulLeftRight F (b.val, (a⁻¹).val)) g _ X
  intro Y
  simp only [map_mul, map_inv, projection_kpLowerBlockLift, hg, LinearMap.mulLeftRight_apply]
  exact blockSum_conjugate_lower a b Y

/-- The signed Weyl element times an upper coordinate with invertible parameter has
an upper, diagonal, lower factorization with exactly the displayed lifts. -/
theorem kpSignedBlockWeyl_mul_upper (x : GeneralLinear r F) (j₁ : σ.Extension)
    (hj₁ : projection σ j₁ = blockSum (x, 1)) :
    let w := kpSignedBlockWeyl σ hn hr
    let j₂ := w * j₁ * w⁻¹
    w * kpUpperBlockLift σ hn hr (ofAdd x.val) =
      kpUpperBlockLift σ hn hr (ofAdd (-(x⁻¹).val)) * j₂ * j₁⁻¹ *
        kpLowerBlockLift σ hn hr (ofAdd (x⁻¹).val) := by
  dsimp only
  let w := kpSignedBlockWeyl σ hn hr
  let j₂ := w * j₁ * w⁻¹
  let U := kpUpperBlockLift σ hn hr
  let L := kpLowerBlockLift σ hn hr
  change w * U (ofAdd x.val) = U (ofAdd (-(x⁻¹).val)) * j₂ * j₁⁻¹ * L (ofAdd (x⁻¹).val)
  have hj₂ : projection σ j₂ = blockSum (1, x) := by
    dsimp only [j₂, w]
    rw [map_mul, map_mul, map_inv, projection_kpSignedBlockWeyl, hj₁]
    exact signedBlockWeyl_conjugate_blockSum x 1
  have hw : w * U (ofAdd (1 : M)) = U (ofAdd (-1)) * L (ofAdd 1) := by
    change U (ofAdd (-1)) * L (ofAdd 1) * U (ofAdd (-1)) * U (ofAdd 1) = _
    rw [mul_assoc, ← map_mul, ← ofAdd_add, neg_add_cancel]
    change U (ofAdd (-1)) * L (ofAdd 1) * U 1 = _
    rw [map_one U, mul_one]
  have hu₁ : j₁ * U (ofAdd 1) * j₁⁻¹ = U (ofAdd x.val) := by
    simpa [U] using conj_kpUpperBlockLift σ hn hr x 1 j₁ hj₁ (1 : M)
  have hu₂ : j₂ * U (ofAdd (-1)) = U (ofAdd (-(x⁻¹).val)) * j₂ := by
    have h : j₂ * U (ofAdd (-1)) * j₂⁻¹ = U (ofAdd (-(x⁻¹).val)) := by
      simpa [U] using conj_kpUpperBlockLift σ hn hr 1 x j₂ hj₂ (-1 : M)
    rw [← h, inv_mul_cancel_right]
  have hl : L (ofAdd 1) * j₁⁻¹ = j₁⁻¹ * L (ofAdd (x⁻¹).val) := by
    have h : j₁ * L (ofAdd 1) * j₁⁻¹ = L (ofAdd (x⁻¹).val) := by
      simpa [L] using conj_kpLowerBlockLift σ hn hr x 1 j₁ hj₁ (1 : M)
    rw [← h]
    group
  calc
    w * U (ofAdd x.val) = j₂ * (w * U (ofAdd 1)) * j₁⁻¹ := by
      rw [← hu₁]
      dsimp only [j₂]
      group
    _ = (j₂ * U (ofAdd (-1))) * (L (ofAdd 1) * j₁⁻¹) := by rw [hw]; group
    _ = _ := by rw [hu₂, hl]; group

end Langlands.KazhdanPatterson
