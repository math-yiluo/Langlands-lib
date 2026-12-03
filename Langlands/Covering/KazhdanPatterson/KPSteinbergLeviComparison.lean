import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaProof

/-! # Levi comparison for the parameter-twisted Steinberg cocycle family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {n : ℕ}
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hc : ∀ r, (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : ∀ r, (typeASteinbergProjection r F).ker →* A)
  (hψ : ∀ r α x y, ψ r (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hskew : ∀ x y, H y x = (H x y)⁻¹)

local notation "K" r => steinbergKPCocycle (hc r) (ψ r) n hn hA H 0
local notation "Cover" r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

private theorem steinbergKPCocycle_apply_twist (r : ℕ) (g h : GeneralLinear r F) :
    steinbergKPCocycle (hc r) (ψ r) n hn hA H c (g, h) = (Cover r) (g, h) := by
  simp only [steinbergKPCocycle, CentralTwoCocycle.pointwiseMul_apply,
    powerBruhatKPCocycle_apply, determinantTwist_apply, zpow_zero, mul_one]

include hψ hskew in
/-- Diagonal values for the cocycle family formed by twisting the parameter-zero cocycle. -/
theorem kpSteinbergFamily_diagonal (r : ℕ) (t v : Fin r → Fˣ) :
    (Cover r) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
  rw [← steinbergKPCocycle_apply_twist hn hA H c hc ψ]
  apply steinbergKPCocycle_diagonal _ _ _ _ _ _ _ (fun i => hψ r (TypeARoot.simple i))
  intro x y
  change (H x y)⁻¹ * (H y x)⁻¹ = 1
  rw [hskew x y, inv_inv, inv_mul_cancel]

set_option maxHeartbeats 600000 in
/-- The pointwise block identity gives a comparison of the Levi extensions with cochain one. -/
def kpSteinbergLeviMapData {r : ℕ} (hr : 0 < r) (B : BlockShape r)
    (hTor : ∀ i, Function.Injective (typeATorusQuotientProjection (B.size i) F)) :
    NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (Cover r) (MonoidHom.id A) (B.leviEmbedding F) where
  cochain _ := 1
  equivariant _ _ := rfl
  compatible g h := by
    change (blockLeviCocycle B (fun i => K (B.size i)) H c) (g, h) * 1 =
      1 * 1 * (Cover r) (B.leviEmbedding F g, B.leviEmbedding F h)
    simp only [mul_one, one_mul, ← steinbergKPCocycle_apply_twist hn hA H c hc ψ]
    exact (blsBlockFormula hr B (fun i => hc (B.size i)) (hc r)
      (fun i => ψ (B.size i)) (ψ r) n hn hA H c hTor
      (fun x y => by rw [hskew x y, mul_inv_cancel])
      (fun i => hψ (B.size i)) (hψ r) g h).symm

end Langlands.KazhdanPatterson
