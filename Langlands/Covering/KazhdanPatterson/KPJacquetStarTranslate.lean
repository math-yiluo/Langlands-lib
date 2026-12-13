import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof
import Langlands.Covering.KazhdanPatterson.KPOddStarScalar
import Langlands.Covering.KazhdanPatterson.KPAdjacentCentralScalar
import Langlands.BaseChange.CentralScalarTranslation

/-! # Block scalar translation of corrected stars -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open JacquetLanglands (IsRegularSemisimple)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]

section
variable (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G" => fun s => CentralTwoCocycle.pointwiseMul ((K) s) (determinantTwist H c)

include hH hψ in
private theorem star_shift_left (a : Fˣ) (x : GeneralLinear r F)
    (hx : IsRegularSemisimple (x ^ n)) :
    (kpTwistedStarMap hn ((K) r) H c (scalar a * x)).left =
      (kpTwistedStarMap hn ((K) r) H c x).left * ((K) r) ((scalar a) ^ n, x ^ n) := by
  have hd := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r
  have hs : kpTwistedStarMap hn ((K) r) H c (scalar a * x) =
      scalarPowerLift ((G) r) n a * kpTwistedStarMap hn ((K) r) H c x := by
    rcases Nat.even_or_odd n with he | ho
    · exact kpTwistedStarMap_scalar_mul_of_even hn he hζ _ H c hA hH
        (kpHilbertPairing_skew hζ H hH) hd a x (kpStarSignScalarLaw_of_regular_pow x he hx a)
    · exact kpTwistedStarMap_scalar_mul_of_odd hn ho _ H c hA hd a x
  rw [hs]
  have hr : (kpTwistedStarMap hn ((K) r) H c x).right = x ^ n :=
    projection_kpTwistedStarMap hn _ H c x
  change 1 * (kpTwistedStarMap hn ((K) r) H c x).left *
    ((G) r) (scalar (a ^ n), (kpTwistedStarMap hn ((K) r) H c x).right) = _
  rw [one_mul, hr, map_pow, CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply,
    map_pow determinant, map_pow H, MonoidHom.pow_apply, hA, one_zpow, mul_one]

variable (B : BlockShape r) (hB : 0 < B.length)

omit [CharZero F] in
include hH hψ hB in
private theorem star_shift_cocycle (z x : B.Levi F) :
    ((G) r) (B.leviEmbedding F (z ^ n), B.leviEmbedding F (x ^ n)) =
      ∏ i, ((K) (B.size i)) ((z i) ^ n, (x i) ^ n) := by
  have hm := (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (hB.trans_le B.length_le) B).compatible (z ^ n) (x ^ n)
  change blockLeviCocycle B (fun i => (K) (B.size i)) H c (z ^ n, x ^ n) * 1 =
    1 * 1 * ((G) r) (B.leviEmbedding F (z ^ n), B.leviEmbedding F (x ^ n)) at hm
  rw [one_mul, one_mul, mul_one] at hm
  rw [← hm, blockLeviCocycle_apply, blockInternalCocycle_apply, map_pow (blockDeterminants B),
    map_pow (torusPairing H c), MonoidHom.pow_apply, hA, mul_one]
  rfl

include hH hψ hB in
private theorem star_shift_once (a : Fin B.length → Fˣ) (x : B.Levi F)
    (hx : ∀ i, IsRegularSemisimple (x i ^ n)) :
    let z := B.blockScalarLevi F a
    (kpLeviStar hn (K) H c B (z * x)).val =
      sectionMap ((G) r) (B.leviEmbedding F (z ^ n)) * (kpLeviStar hn (K) H c B x).val := by
  intro z
  apply NormalizedTwoCocycle.Extension.ext
  · simp only [kpLeviStar, NormalizedTwoCocycle.Extension.mul_left,
      NormalizedTwoCocycle.Extension.sectionMap_left, NormalizedTwoCocycle.Extension.sectionMap_right,
      one_mul, star_shift_cocycle hζ hn hA H hH c hc ψ hψ B hB]
    rw [show ∀ (g : GeneralLinear r F) (u : rootsOfUnity n F), g • u = u from fun _ _ => rfl,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => star_shift_left hζ hn hA H hH c hc ψ hψ (a i) (x i) (hx i)
  · change B.leviEmbedding F ((z * x) ^ n) = B.leviEmbedding F (z ^ n) * B.leviEmbedding F (x ^ n)
    rw [(show Commute z x from B.blockScalarLevi_commute F a x).mul_pow, map_mul]

set_option maxHeartbeats 600000 in
include hH hψ hB in
/-- One central element translates all regular-power block stars. -/
theorem kpLeviStar_translates (a : Fin B.length → Fˣ) :
    let z := B.blockScalarLevi F a
    ∃ Z : leviPreimage B ((G) r), Z ∈ Subgroup.center _ ∧
      projection ((G) r) Z.val = B.leviEmbedding F (z ^ n) ∧
      ∀ (x : B.Levi F), (∀ i, IsRegularSemisimple (x i ^ n)) → ∀ j : ℕ,
        kpLeviStar hn (K) H c B (z ^ j * x) = Z ^ j * kpLeviStar hn (K) H c B x := by
  intro z
  let Z : leviPreimage B ((G) r) :=
    ⟨sectionMap ((G) r) (B.leviEmbedding F (z ^ n)), z ^ n, rfl⟩
  refine ⟨Z, ?_, rfl, ?_⟩
  · obtain ⟨w, hw⟩ := coverBlockScalarPower_mem_center B ((G) r) n hA a
    have hk : Z.val * w.val.val⁻¹ ∈ (projection ((G) r)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hw, coverBlockScalarPower, map_pow]
      change B.leviEmbedding F (z ^ n) * ((B.leviEmbedding F z) ^ n)⁻¹ = 1
      rw [map_pow, mul_inv_cancel]
    have hd : Z * w.val⁻¹ ∈ Subgroup.center (leviPreimage B ((G) r)) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      exact Subtype.ext (Subgroup.mem_center_iff.mp (((G) r).ker_projection_le_center hk) y.val)
    simpa only [inv_mul_cancel_right] using (Subgroup.center _).mul_mem hd w.property
  · intro x hx j
    induction j with
    | zero => simp
    | succ j ih =>
      have hr (i : Fin B.length) : IsRegularSemisimple ((z ^ j * x) i ^ n) := by
        simp only [z, Pi.mul_apply, Pi.pow_apply, BlockShape.blockScalarLevi_apply]
        have hcmt : Commute (scalar (a i)) (x i) := Matrix.GeneralLinearGroup.scalar_commute _ _
        rw [(hcmt.pow_left j).mul_pow,
          ← map_pow scalar, ← map_pow scalar]
        exact BaseChange.isRegularSemisimple_scalar_mul (hx i) _
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc, ← ih]
      exact Subtype.ext (star_shift_once hζ hn hA H hH c hc ψ hψ B hB a _ hr)

end

section Ratios

private theorem ratio_left {X A : Type} [Group X] [CommGroup A]
    (σ : CentralTwoCocycle X A) (s t : σ.Extension) (h : projection σ s = projection σ t) :
    (s * t⁻¹).left = s.left / t.left := by
  have he : s * t⁻¹ = inl σ (s.left / t.left) := by
    rw [mul_inv_eq_iff_eq_mul]
    apply NormalizedTwoCocycle.Extension.ext
    · change s.left = s.left / t.left * t.left * σ (1, t.right)
      simp
    · change s.right = 1 * t.right
      exact h.trans (one_mul _).symm
  rw [he]
  rfl

variable (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (B : BlockShape r)

local notation "σ" => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)
local notation "S" => kpLeviStar hn K H c B
local notation "A" => kpTwistedStarMap hn (K r) H c

omit [CharZero F] [NeZero n] in
/-- The block identity on first coordinates identifies the entire ambient lift. -/
theorem kpLeviStar_ambient (x : B.Levi F)
    (h : (A (B.leviEmbedding F x)).left =
      ∏ i, (kpTwistedStarMap hn (K (B.size i)) H c (x i)).left) :
    A (B.leviEmbedding F x) = (S x).val := by
  apply NormalizedTwoCocycle.Extension.ext h
  change projection σ (A (B.leviEmbedding F x)) = B.leviEmbedding F (x ^ n)
  rw [projection_kpTwistedStarMap, map_pow]

omit [CharZero F] [NeZero n] in
/-- A common central shift cancels in the ratio of two translated stars. -/
theorem kpLeviStar_ratio (x t : B.Levi F) (ht : ∀ i, t i ^ n = x i ^ n)
    (Z : leviPreimage B σ) (hZ : Z ∈ Subgroup.center _) (y u : GeneralLinear r F)
    (hy : A y = (Z * S x).val) (hu : A u = (Z * S t).val) :
    kpTwistedStarLiftRatio hn (K r) H c y u =
      ∏ i, kpTwistedStarLiftRatio hn (K (B.size i)) H c (x i) (t i) := by
  have he : (Z * S x) * (Z * S t)⁻¹ = S x * (S t)⁻¹ := by
    rw [← Subgroup.mem_center_iff.mp hZ (S x), ← Subgroup.mem_center_iff.mp hZ (S t),
      mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  rw [kpTwistedStarLiftRatio, hy, hu, ← Subgroup.coe_inv, ← Subgroup.coe_mul, he,
    Subgroup.coe_mul, Subgroup.coe_inv, ratio_left σ]
  · change (∏ i, (kpTwistedStarMap hn (K (B.size i)) H c (x i)).left) /
      (∏ i, (kpTwistedStarMap hn (K (B.size i)) H c (t i)).left) = _
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => (ratio_left _ _ _ ?_).symm
    rw [projection_kpTwistedStarMap, projection_kpTwistedStarMap, ht]
  · change B.leviEmbedding F (x ^ n) = B.leviEmbedding F (t ^ n)
    exact congrArg (B.leviEmbedding F) (funext ht).symm

end Ratios
end Langlands.KazhdanPatterson
