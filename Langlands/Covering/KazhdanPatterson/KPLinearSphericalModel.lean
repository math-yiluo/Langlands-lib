import Langlands.Covering.KazhdanPatterson.KPSphericalCartan
import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner

/-! # The spherical model for the ordinary general linear group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor
open Multiplicative

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {m : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement v ϖ)
  (χ : Fˣ →* ℂˣ)

/-- The degree-one spherical model uses the ordinary inclusions of the integral and
unipotent subgroups, and the full lattice of uniformizer powers. -/
def linearSphericalModel
    (hχ : ∀ a : Fˣ, GeneralLinear.scalar a ∈ integralSubgroup v.integer m → χ a = 1) :
    CoverSphericalModel v m (GeneralLinear (m + 1) F) Fˣ where
  n := 1
  n_ne_zero := one_ne_zero
  ϖ := ϖ
  hϖ := hϖ
  proj := MonoidHom.id _
  ζ := GeneralLinear.scalar
  ζ_comm a g := Matrix.GeneralLinearGroup.scalar_commute a g
  proj_ζ a := ⟨a, rfl⟩
  ker_proj e he := ⟨1, (map_one GeneralLinear.scalar).trans he.symm⟩
  χ := χ
  κ := (integralSubgroup v.integer m).subtype
  proj_κ _ := rfl
  χ_eq_one a k hk := hχ a (hk ▸ k.property)
  nU := (upperUnipotent (m + 1) F).subtype
  proj_nU _ := rfl
  conj_nU _ _ _ := rfl
  nU_eq_κ _ _ h := h
  nL := (lowerUnipotent (m + 1) F).subtype
  proj_nL _ := rfl
  conj_nL _ _ _ := rfl
  nL_eq_κ _ _ h := h
  t := {
    toFun := fun b => torus ϖ (toAdd b)
    map_one' := by
      change torus ϖ (0 : Fin (m + 1) → ℤ) = 1
      simp only [torus, Pi.zero_apply, zpow_zero]
      exact map_one (diagonalUnits : (Fin (m + 1) → Fˣ) →* GeneralLinear (m + 1) F)
    map_mul' := fun a b => GeneralLinear.Iwasawa.torus_add (ϖ := ϖ) (toAdd a) (toAdd b) }
  proj_t b := by simp
  tC := ϖ
  ζ_tC := by
    change GeneralLinear.scalar ϖ = diagonalUnits (fun i : Fin (m + 1) => ϖ ^ (1 : ℤ))
    simp only [zpow_one, diagonalUnits_const_eq_scalar]
  t_comm_κ b d _ := by
    change diagonalUnits (fun i => ϖ ^ toAdd b i) * diagonalUnits d =
      diagonalUnits d * diagonalUnits (fun i => ϖ ^ toAdd b i)
    rw [← map_mul, ← map_mul, mul_comm]
  perm_conj_t w _ b := permutation_inv_conj_diagonalUnits w (fun i => ϖ ^ toAdd b i)
  dichotomy e l he := by
    refine Or.inr ⟨ofAdd l, 1, 1, ?_⟩
    change e = torus ϖ l * GeneralLinear.scalar 1 * (1 : GeneralLinear (m + 1) F)
    change e = torus ϖ l at he
    simpa only [map_one, mul_one] using he

end Langlands.KazhdanPatterson
