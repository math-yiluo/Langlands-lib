import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedCoroot
import Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts

/-! # Comparison of level and Bruhat coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {r n : ℕ}

section LevelNormalization

variable (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)} (s : J →* σ.Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- Pull back the level cochain to the linear group. The same determinant twist appears in both
cocycles. -/
def kpLevelNormalizationMapData :
    NormalizedTwoCocycle.MapData (kpPullbackCocycle (σ.levelNormalizedCocycle s) H c)
      (kpPullbackCocycle σ H c) (MonoidHom.id A) (MonoidHom.id (GeneralLinear r F)) where
  cochain g := σ.levelCochain s (determinantEmbedding g)
  equivariant _ _ := rfl
  compatible g h := by
    have hcomp := (σ.levelNormalizationMapData s).compatible
      (determinantEmbedding g) (determinantEmbedding h)
    rw [← map_mul determinantEmbedding] at hcomp
    change (σ.levelNormalizedCocycle s) (determinantEmbedding g, determinantEmbedding h) *
      σ.levelCochain s (determinantEmbedding (g * h)) =
      σ.levelCochain s (determinantEmbedding g) *
        σ.levelCochain s (determinantEmbedding h) *
        σ (determinantEmbedding g, determinantEmbedding h) at hcomp
    change ((σ.levelNormalizedCocycle s) (determinantEmbedding g, determinantEmbedding h) *
      determinantTwist H (c + 1) (g, h)) * σ.levelCochain s (determinantEmbedding (g * h)) =
      σ.levelCochain s (determinantEmbedding g) * σ.levelCochain s (determinantEmbedding h) *
        (σ (determinantEmbedding g, determinantEmbedding h) * determinantTwist H (c + 1) (g, h))
    rw [mul_right_comm, hcomp, mul_assoc]

end LevelNormalization

section PowerLifts

variable {B : Type u} [CommGroup B]
  {σ : CentralTwoCocycle (GeneralLinear r F) A} {τ : CentralTwoCocycle (GeneralLinear r F) B}
  (f : σ.Extension →* τ.Extension)
  (hf : ∀ z, (f z).right = z.right) (hB : ∀ a : B, a ^ n = 1)

include hf hB in
/-- The power root lift commutes with homomorphisms over the identity on the linear group when
the target coefficients have exponent dividing `n`. -/
theorem map_kpLocalPowerRootLift {i j : Fin r} (hij : i ≠ j) (t : F) :
    f (kpLocalPowerRootLift σ n hij t) = kpLocalPowerRootLift τ n hij t := by
  simp only [kpLocalPowerRootLift, map_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection τ) τ.ker_projection_le_center
  · intro z hz
    exact τ.ker_projection_pow n hB z (MonoidHom.mem_ker.mp hz)
  · exact hf _

include hf hB in
/-- The canonical coroot word commutes with homomorphisms over the identity on the linear
group when the target coefficients have exponent dividing `n`. -/
theorem map_kpLocalCorootLift {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    f (kpLocalCorootLift σ n hij a) = kpLocalCorootLift τ n hij a := by
  simp only [kpLocalCorootLift, kpLocalWeylRootLift, map_mul, map_kpLocalPowerRootLift f hf hB]

end PowerLifts

section Projection

variable (σ : CentralTwoCocycle (GeneralLinear r F) A) (hn : (n : F) ≠ 0)

include hn in
private theorem projection_kpLocalPowerRootLift {i j : Fin r} (hij : i ≠ j) (t : F) :
    projection σ (kpLocalPowerRootLift σ n hij t) =
      toGL (SpecialLinearGroup.transvection hij t) := by
  rw [kpLocalPowerRootLift, map_pow, projection_sectionMap]
  rw [show transvectionUnit hij ((n : F)⁻¹ * t) =
    GeneralLinear.transvectionUnit i j hij ((n : F)⁻¹ * t) from Units.ext rfl,
    transvectionUnit_pow, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact Units.ext rfl

include hn in
/-- The coroot word projects to the diagonal with entries `a` and `a⁻¹` at the two root
indices when `(n : F) ≠ 0`. -/
theorem projection_kpLocalCorootLift {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    projection σ (kpLocalCorootLift σ n hij a) = diagonalUnits (kpRootDiagonal i j a) := by
  rw [kpLocalCorootLift, map_mul]
  have hw (b : Fˣ) : projection σ (kpLocalWeylRootLift σ n hij b) =
      toGL (rootWeylMatrix i j hij b) := by
    simp only [kpLocalWeylRootLift, rootWeylMatrix, map_mul, projection_kpLocalPowerRootLift σ hn]
  rw [hw, hw, ← map_mul, toGL_rootWeylMatrix_mul_negOne]
  congr 1
  exact funext fun k => (kpRootDiagonal_apply hij a k).symm

end Projection

section Steinberg

variable (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
  (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)

local notation "C" => steinbergPushoutCocycle hc ρ
local notation "P" => kpPullbackCocycle (CentralTwoCocycle.levelNormalizedCocycle C s) H c
local notation "Q" => steinbergKPCocycle hc ρ n hn hA H c

/-- The level-normalized pullback and the normalized Bruhat extension are equivalent through
their common determinant-twisted Steinberg pushout. -/
def kpLevelNormalizedBruhatEquiv : (P).Extension ≃* (Q).Extension :=
  ((kpLevelNormalizationMapData C s H c).toMulEquiv Function.bijective_id
    Function.bijective_id).trans (steinbergKPCocycle_equiv hc ρ n hn hA H c).symm

local notation "e" => kpLevelNormalizedBruhatEquiv hc ρ s hn hA H c

@[simp]
theorem kpLevelNormalizedBruhatEquiv_right (z : (P).Extension) : (e z).right = z.right := by
  change (steinbergKPCocycle_equiv hc ρ n hn hA H c (e z)).right = z.right
  change ((steinbergKPCocycle_equiv hc ρ n hn hA H c)
    ((steinbergKPCocycle_equiv hc ρ n hn hA H c).symm _)).right = _
  rw [MulEquiv.apply_symm_apply]
  rfl

@[simp]
theorem kpLevelNormalizedBruhatEquiv_inl (a : A) : e (inl P a) = inl Q a := by
  apply (steinbergKPCocycle_equiv hc ρ n hn hA H c).injective
  change (steinbergKPCocycle_equiv hc ρ n hn hA H c)
      ((steinbergKPCocycle_equiv hc ρ n hn hA H c).symm
        ((kpLevelNormalizationMapData C s H c).toMonoidHom (inl P a))) =
    (steinbergKPCocycleMapData hc ρ n hn hA H c).toMonoidHom (inl Q a)
  rw [MulEquiv.apply_symm_apply]
  simp

/-- The change to normalized Bruhat coordinates preserves the canonical coroot word. -/
theorem kpLevelNormalizedBruhatEquiv_coroot {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    e (kpLocalCorootLift P n hij a) = kpLocalCorootLift Q n hij a :=
  map_kpLocalCorootLift (e).toMonoidHom
    (kpLevelNormalizedBruhatEquiv_right hc ρ s hn hA H c) hA hij a

/-- In normalized Bruhat coordinates the canonical coroot lift of an `n`-th power
is the torus section at that power, if the Steinberg defects have the inverse-symbol values
and the symbol is skew. -/
theorem kpLevelNormalizedBruhatEquiv_powerCoroot
    (hρ : ∀ α x y, ρ (typeASteinbergDefect α x y) = (H x y)⁻¹)
    (hskew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1)
    {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    e (kpLocalCorootLift P n hij (a ^ n)) =
      sectionMap Q (diagonalUnits (kpRootDiagonal i j a ^ n)) := by
  let d : Fˣ →* GeneralLinear r F := diagonalUnits.comp (kpRootDiagonal i j)
  let l (x : Fˣ) := e (kpLocalCorootLift P n hij x)
  have hr (x : Fˣ) : (l x).right = d x :=
    (kpLevelNormalizedBruhatEquiv_right hc ρ s hn hA H c _).trans
      (projection_kpLocalCorootLift P hn hij x)
  have hQ (x y : Fˣ) : Q (d x, d y) = (H x y)⁻¹ :=
    (steinbergKPCocycle_diagonal hc ρ n hn hA H c (fun k => hρ (TypeARoot.simple k)) hskew
      (kpRootDiagonal i j x) (kpRootDiagonal i j y)).trans (torusPairing_kpRootDiagonal H c hij x y)
  have hdef (x y : Fˣ) : l x * l y * (l (x * y))⁻¹ = inl Q (Q (d x, d y)) := by
    have h := congrArg e (kpLevelNormalizedCorootLift_defect hc ρ s H c hn hA hij x y)
    simpa only [map_mul, map_inv, kpLevelNormalizedBruhatEquiv_inl, hρ, hQ, l] using h
  have hmul (x y : Fˣ) : (l (x * y)).left = (l x).left * (l y).left := by
    have h := congrArg (fun z : (Q).Extension => z.left) (mul_inv_eq_iff_eq_mul.mp (hdef x y))
    change (l x).left * (l y).left * Q ((l x).right, (l y).right) =
      Q (d x, d y) * (l (x * y)).left * Q (1, (l (x * y)).right) at h
    rw [hr x, hr y, NormalizedTwoCocycle.one_left, mul_one, mul_comm (Q (d x, d y))] at h
    exact (mul_right_cancel h).symm
  let b : Fˣ →* A := MonoidHom.mk' (fun x => (l x).left) hmul
  apply NormalizedTwoCocycle.Extension.ext
  · change b (a ^ n) = 1
    rw [map_pow, hA]
  · change (l (a ^ n)).right = diagonalUnits (kpRootDiagonal i j a ^ n)
    rw [hr]
    exact congrArg diagonalUnits (map_pow (kpRootDiagonal i j) a n)

end Steinberg

end Langlands.KazhdanPatterson
