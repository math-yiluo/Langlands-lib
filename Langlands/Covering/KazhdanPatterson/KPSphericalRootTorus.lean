import Langlands.Covering.KazhdanPatterson.KPSphericalTranslatedSymmetry
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne

/-! # Rank-one torus factors in a spherical model -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa Conductor Multiplicative

variable {F : Type*} [Field F] [ValuativeRel F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  {i j : Fin (m+1)} (h : i.val + 1 = j.val)

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "s" => simpleReflection i j
local notation "S" => integralPerm v (simpleReflection i j)
local notation "R" => permutation (m+1) F (simpleReflection i j)
local notation "D" => ((M.ϖ ^ (M.n : ℤ) : Fˣ) : F)

/-- Lower transvection obtained by conjugation by the simple reflection. -/
def rootLower (x : F) : E := (M.κ S)⁻¹ * M.nU (simpleUpper h x) * M.κ S

/-- The diagonal factor in the simple-reflection Bruhat factorization. -/
def rootTorus (x : F) : E := (M.nU (simpleUpper h x⁻¹))⁻¹ *
  ((M.κ S)⁻¹ * M.nU (simpleUpper h x)) * (M.rootLower h x⁻¹)⁻¹

lemma root_factorization (x : F) : (M.κ S)⁻¹ * M.nU (simpleUpper h x) =
    M.nU (simpleUpper h x⁻¹) * M.rootTorus h x * M.rootLower h x⁻¹ := by
  unfold rootTorus
  group

lemma proj_rootLower (x : F) : M.proj (M.rootLower h x) =
    PositiveSpherical.transvectionUnit j i (ne_of_succ h).symm x := by
  rw [rootLower, map_mul, map_mul, map_inv, M.proj_κ, M.proj_nU]
  exact permutation_inv_conj_transvectionUnit_simple h x

lemma proj_rootTorus (x : Fˣ) : M.proj (M.rootTorus h x) =
    diagonalUnits (kpRankOneDiagonal i j x) := by
  have he := permutation_inv_mul_transvectionUnit h x.ne_zero
  have hd : (fun a => if a = i then -(Units.mk0 (x : F) x.ne_zero)⁻¹
      else if a = j then Units.mk0 (x : F) x.ne_zero else 1) = kpRankOneDiagonal i j x := by
    simp only [Units.mk0_val]
    rfl
  rw [hd] at he
  simp only [rootTorus, map_mul, map_inv, M.proj_nU, M.proj_κ, M.proj_rootLower,
    simpleUpper, integralPerm, he]
  group

lemma integralPerm_swap_inv : (S)⁻¹ = S := by
  apply Subtype.ext
  change (R)⁻¹ = R
  rw [permutation_inv, show (s)⁻¹ = s from Equiv.swap_inv i j]

lemma rootTorus_scale (a : E) {d : Fin (m+1) → Fˣ} (hd : M.proj a = diagonalUnits d) (x : F) :
    M.rootTorus h ((d i : F)⁻¹ * (d j : F) * x) =
      ((M.κ S)⁻¹ * a * M.κ S)⁻¹ * M.rootTorus h x * a := by
  have he : M.proj ((M.κ S)⁻¹ * a * M.κ S) = diagonalUnits (d ∘ s) := by
    rw [map_mul, map_mul, map_inv, M.proj_κ, hd]
    exact permutation_inv_conj_diagonalUnits s d
  have h1 := M.simpleUpper_conj_diag h _ he x⁻¹
  have hi : ((d i : F)⁻¹ * (d j : F) * x)⁻¹ =
      ((d ∘ s) i : F)⁻¹ * ((d ∘ s) j : F) * x⁻¹ := by
    simp only [Function.comp_apply, simpleReflection, Equiv.swap_apply_left, Equiv.swap_apply_right,
      mul_inv, inv_inv]
    ring
  have hs : (M.κ S)⁻¹ = M.κ S := by rw [← map_inv, integralPerm_swap_inv]
  have h2 : M.nU (simpleUpper h (((d i : F)⁻¹ * (d j : F) * x)⁻¹)) =
      (M.κ S * a * (M.κ S)⁻¹)⁻¹ * M.nU (simpleUpper h x⁻¹) * (M.κ S * a * (M.κ S)⁻¹) := by
    rw [hi, ← h1, hs]
  have hl : M.rootLower h ((d i : F)⁻¹ * (d j : F) * x)⁻¹ = a⁻¹ * M.rootLower h x⁻¹ * a := by
    rw [rootLower, h2, rootLower]
    group
  rw [rootTorus, hl, hi, ← h1, ← M.simpleUpper_conj_diag h a hd x, rootTorus]
  group

/-- Commutation of the lattice lifts with elements above the diagonal torus. -/
def LatticeCommutesWithTorus : Prop :=
  ∀ (b : Multiplicative (Fin (m+1) → ℤ)) (a : E) (d : Fin (m+1) → Fˣ),
    M.proj a = diagonalUnits d → Commute (M.t b) a

lemma rootTorus_dilate (hc : M.LatticeCommutesWithTorus) (x : Fˣ) :
    M.rootTorus h x = M.t (latticeRoot i j) * M.rootTorus h (D * (x : F)) := by
  let b : Multiplicative (Fin (m+1) → ℤ) := ofAdd (Pi.single j (1 : ℤ))
  have he := M.rootTorus_scale h _ (M.proj_t_eq_diagonalUnits b) (x : F)
  have h1 : (M.n • toAdd b) i = 0 := by simp [b, (ne_of_succ h)]
  have h2 : (M.n • toAdd b) j = M.n := by simp [b]
  have h3 : ofAdd (toAdd b ∘ s) = latticeRoot i j * b := by
    apply toAdd.injective
    funext a
    by_cases hai : a = i
    · subst a; simp [b, latticeRoot, simpleReflection, ne_of_succ h]
    by_cases haj : a = j
    · subst a; simp [b, latticeRoot, simpleReflection, (ne_of_succ h).symm]
    simp [b, latticeRoot, simpleReflection, Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
  have h4 : (M.κ S)⁻¹ * M.t b * M.κ S = M.t (ofAdd (toAdd b ∘ s)) :=
    M.perm_conj_t s (integralPerm v s).property b
  simp only [h1, h2, zpow_zero, Units.val_one, inv_one, one_mul, h4, h3, map_mul] at he
  have hm := (hc b _ _ (M.proj_rootTorus h x)).eq
  rw [he, mul_assoc _ (M.rootTorus h x), ← hm, ← map_mul, mul_comm (latticeRoot i j) b, map_mul]
  group

end Langlands.KazhdanPatterson.CoverSphericalModel
