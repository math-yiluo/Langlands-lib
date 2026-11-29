import Langlands.Geometry.Building.TorusFiltration.TameGalois
import Langlands.Geometry.Building.KPLocalTorusCharacterFiltration
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Lie.RootOrbitCharacterDescent

/-! # Principal roots of positive-depth torus points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "A" => sepClosureIntegers F
local notation "v" => sepClosureValuation F
local notation "ν" => algebraicExtensionAddValuation F Ω

private local instance rootNormedField : NontriviallyNormedField F := localNormedField F
private local instance rootUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance rootComplete : CompleteSpace F := localNormedField_complete F

/-- Principal units of `F^sep` are closed under multiplication. -/
theorem principal_mul {a b : Ω} (ha : v (a - 1) < 1) (hb : v (b - 1) < 1) :
    v (a * b - 1) < 1 := by
  have h : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [h]
  apply Valuation.map_add_lt
  · rw [map_mul, value_eq_one_of_sub_one_lt F ha, one_mul]
    exact hb
  · exact ha

/-- Galois automorphisms over `F` preserve principal units of `F^sep`. -/
theorem principal_galois (σ : Ω ≃ₐ[K] Ω) {a : Ω} (ha : v (a - 1) < 1) :
    v (σ a - 1) < 1 := by
  have h := Kottwitz.CompositumUniformizer.sepClosureValuation_map F
    (σ.restrictScalars F) (a - 1)
  rw [map_sub, map_one, AlgEquiv.restrictScalars_apply] at h
  rw [h]
  exact ha

set_option maxHeartbeats 3200000 in
/-- Every point of the positive-depth geometric character congruence of a torus over the
maximal unramified extension has a `d`-th root in the same congruence subgroup, for every
`d` that is a unit of the valuation ring of `F^sep`. -/
theorem exists_pow_eq_of_mem_localGeometricCharacterCongruence
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) {r : ℝ≥0} (hr : 0 < r) {d : ℕ} (hd : IsUnit (d : A))
    {t : rationalPoints T.toGrp} (ht : t ∈ localGeometricCharacterCongruence F T r) :
    ∃ y ∈ localGeometricCharacterCongruence F T r, y ^ d = t := by
  let Ls := localTorusSplittingData F T hT
  have hΩ : IsSplitTorus (baseChanged K Ω T.toGrp) :=
    Ls.splits.baseChange_fieldTower K Ls.L Ω T.toGrp
  let : IsGalois K Ω := IsGalois.tower_top_of_isGalois F K Ω
  let te := rationalExtend K Ω T.toGrp t
  let z : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap K Ω)).obj T) → Ωˣ :=
    fun χ => rationalCharacterEval (baseChangedCharacter K Ω T χ) te
  change t ∈ extendedCharacterCongruence K Ω ν T.toGrp r at ht
  rw [mem_extendedCharacterCongruence, mem_characterCongruence] at ht
  have hr' : (0 : WithTop ℝ) < ((r : ℝ) : WithTop ℝ) := by exact_mod_cast hr
  have hzν : ∀ χ, ((r : ℝ) : WithTop ℝ) ≤ ν ((z χ : Ω) - 1) := fun χ =>
    (mem_addValuationUnitFiltration_of_pos ν hr _).mp (ht (baseChangedCharacter K Ω T χ))
  have hz : ∀ χ, v ((z χ : Ω) - 1) < 1 := fun χ =>
    (geometricValue_pos_iff F _).mp (hr'.trans_le (hzν χ))
  choose c hc hcv using fun χ => exists_principal_root hd (hz χ)
  have hcp : ∀ χ, v (c χ - 1) < 1 := fun χ => (hcv χ).trans_lt (hz χ)
  have hc₀ : ∀ χ, c χ ≠ 0 := fun χ h => by
    have h₁ := hcp χ
    rw [h, zero_sub, Valuation.map_neg, map_one] at h₁
    exact lt_irrefl _ h₁
  have hzadd : ∀ χ ψ, z (χ + ψ) = z χ * z ψ := fun χ ψ => by
    change rationalCharacterEval (baseChangedCharacter K Ω T χ + baseChangedCharacter K Ω T ψ)
      te = _
    rw [rationalCharacterEval_add]
  have hcadd : ∀ χ ψ, c (χ + ψ) = c χ * c ψ := fun χ ψ => by
    apply eq_of_principal_pow_eq hd _ (hcp _) (principal_mul F (hcp χ) (hcp ψ))
    rw [mul_pow, hc, hc, hc, hzadd, Units.val_mul]
  let φ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap K Ω)).obj T) →+
      Additive Ωˣ :=
    AddMonoidHom.mk' (fun χ => Additive.ofMul (Units.mk0 (c χ) (hc₀ χ))) (fun χ ψ => by
      apply Additive.toMul.injective
      apply Units.ext
      change c (χ + ψ) = c χ * c ψ
      exact hcadd χ ψ)
  have hφ : ∀ χ, (((φ χ).toMul : Ωˣ) : Ω) = c χ := fun χ => rfl
  have hzval : ∀ χ, (z χ : Ω) =
      Lie.characterValue χ (rationalBaseChangePoint K Ω T (rationalCoeffEquiv K T.toGrp t)) :=
    fun χ => rationalCharacterEval_baseChangedCharacter K Ω T χ t
  have hequiv : ∀ (σ : Ω ≃ₐ[K] Ω) χ,
      (((φ (characterLattice.galoisRepresentation K Ω T σ χ)).toMul : Ωˣ) : Ω) =
        σ (((φ χ).toMul : Ωˣ) : Ω) := by
    intro σ χ
    rw [hφ, hφ]
    have hzσ : (z (characterLattice.galoisRepresentation K Ω T σ χ) : Ω) = σ (z χ : Ω) := by
      rw [hzval, hzval, characterValue_galoisRepresentation_rationalBaseChangePoint]
    apply eq_of_principal_pow_eq hd _ (hcp _) (principal_galois F σ (hcp χ))
    rw [hc, ← map_pow, hc, hzσ]
  obtain ⟨h, hh⟩ := exists_rationalPoint_characterValue_eq_of_equivariant K Ω T hΩ φ hequiv
  let y := (rationalCoeffEquiv K T.toGrp).symm h
  have hy : ∀ χ, (rationalCharacterEval (baseChangedCharacter K Ω T χ)
      (rationalExtend K Ω T.toGrp y) : Ω) = c χ := fun χ => by
    rw [rationalCharacterEval_baseChangedCharacter, MulEquiv.apply_symm_apply, hh]
    rfl
  refine ⟨y, ?_, ?_⟩
  · change y ∈ extendedCharacterCongruence K Ω ν T.toGrp r
    rw [mem_extendedCharacterCongruence, mem_characterCongruence]
    intro χ
    rw [mem_addValuationUnitFiltration_of_pos ν hr]
    have h₁ := hy χ
    change (rationalCharacterEval χ (rationalExtend K Ω T.toGrp y) : Ω) = c χ at h₁
    rw [h₁, addValue_eq_of_value_eq F (hcv χ)]
    exact hzν χ
  · apply rationalExtend_injective_of_isAffine K Ω T.toGrp
    rw [← mul_inv_eq_one]
    apply eq_one_of_rationalCharacters_of_isSplitTorus
      ((CommGroupScheme.baseChange (baseMap K Ω)).obj T) hΩ
    intro χ
    let χ' : rationalCharacters (baseChanged K Ω T.toGrp) := χ
    change rationalCharacterEval χ' (rationalExtend K Ω T.toGrp (y ^ d) *
      (rationalExtend K Ω T.toGrp t)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_pow]
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one]
    have h₁ := hy χ'
    change (rationalCharacterEval χ' (rationalExtend K Ω T.toGrp y) : Ω) = c χ' at h₁
    change (rationalCharacterEval χ' (rationalExtend K Ω T.toGrp y) : Ω) ^ d *
      ((rationalCharacterEval χ' te : Ωˣ) : Ω)⁻¹ = 1
    rw [h₁, hc]
    exact mul_inv_cancel₀ (Units.ne_zero _)

end Langlands.Geometry.Building
