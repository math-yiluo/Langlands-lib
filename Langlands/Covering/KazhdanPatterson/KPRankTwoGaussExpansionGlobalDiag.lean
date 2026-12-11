import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionGlobalLift

/-! # The central discrepancies of the conjugated rational translates in the rank-two Weil cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)

attribute [local instance] trivialCoefficientAction

universe u

section Central

variable {G A : Type*} [Group G] [CommGroup A] (τ : CentralTwoCocycle G A)

/-- Conjugation by two elements with the same projection agrees. -/
theorem conj_eq_of_projection_eq {x y : τ.Extension} (h : projection τ x = projection τ y)
    (z : τ.Extension) : x * z * x⁻¹ = y * z * y⁻¹ := by
  have hp : projection τ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have hx : x * y⁻¹ = inl τ (x * y⁻¹).left := NormalizedTwoCocycle.Extension.ext rfl hp
  have hx' : x = inl τ (x * y⁻¹).left * y := by rw [← hx, inv_mul_cancel_right]
  have hcomm : ∀ w : τ.Extension, Commute (inl τ (x * y⁻¹).left) w := fun w =>
    (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center τ _) w).symm
  have key : ∀ w, inl τ (x * y⁻¹).left * w * (inl τ (x * y⁻¹).left)⁻¹ = w := fun w => by
    rw [(hcomm w).eq, mul_inv_cancel_right]
  rw [hx', mul_inv_rev, show inl τ (x * y⁻¹).left * y * z * (y⁻¹ * (inl τ (x * y⁻¹).left)⁻¹) =
    inl τ (x * y⁻¹).left * (y * z * y⁻¹) * (inl τ (x * y⁻¹).left)⁻¹ by group, key]

end Central

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
/-- `diag(c⁻¹ t₁⁻¹, c t₀⁻¹) · w diag(t₀, t₁) w⁻¹ · diag(c, c⁻¹) = 1` over the field. -/
theorem diag_weyl_diag_eq_one (t : Fin 2 → Kˣ) (c : Kˣ) :
    diagonalMatrixUnits K ![c⁻¹ * (t 1)⁻¹, c * (t 0)⁻¹] *
        (GeneralLinear.permutation 2 K Fin.revPerm * diagonalMatrixUnits K t *
          (GeneralLinear.permutation 2 K Fin.revPerm)⁻¹) *
        diagonalMatrixUnits K ![c, c⁻¹] = 1 := by
  rw [weyl_conj_diag, ← map_mul, ← map_mul]
  rw [show ![c⁻¹ * (t 1)⁻¹, c * (t 0)⁻¹] * (t ∘ Fin.revPerm) * ![c, c⁻¹] = 1 by
    funext i
    fin_cases i <;> simp [Fin.revPerm_apply]]
  exact map_one _

theorem map_permutation (v : NumberFieldPlace K) :
    Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K v))
      (GeneralLinear.permutation 2 K Fin.revPerm) =
        GeneralLinear.permutation 2 (placeCompletion K v) Fin.revPerm := by
  apply Units.ext
  ext i j
  simp [Matrix.GeneralLinearGroup.map, GeneralLinear.permutation_coe, Equiv.Perm.permMatrix]

variable {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

include hcoeff hTor in
/-- A family over the Weyl element lies over the local permutation matrix at every place. -/
theorem right_of_coverMap_weyl {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (v : NumberFieldPlace K) :
    projection _ (s' v) = GeneralLinear.permutation 2 (placeCompletion K v) Fin.revPerm := by
  change (s' v).right = _
  rw [← (D₀).coverMap_right_apply, hs', rationalLift_right_apply hζ hc ρ hJ s hs hcoeff hTor,
    map_permutation]

include hcoeff hTor in
/-- **The central discrepancy of `y(γ_c) · w y(t) w⁻¹`.** For lifts `y` of the rational diagonal
matrices and a family `s'` over the Weyl element, the family `y(γ_c) s' y(t) s'⁻¹` with
`γ_c = (c⁻¹ t₁⁻¹, c t₀⁻¹)` is a central family of total coefficient one times the inverse of the
family of local lifts `f_v(c)` of `diag(c, c⁻¹)`. -/
theorem exists_ker_diag (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (t : Fin 2 → Kˣ) (c : Kˣ) :
    ∃ a : (D₀).RestrictedLocalCovers, a ∈ (D₀).coverMap.ker ∧
      y ![c⁻¹ * (t 1)⁻¹, c * (t 0)⁻¹] * s' * y t * s'⁻¹ = a * (diagFamily (D₀) c)⁻¹ := by
  refine ⟨y ![c⁻¹ * (t 1)⁻¹, c * (t 0)⁻¹] * s' * y t * s'⁻¹ * diagFamily (D₀) c, ?_, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_mul, map_inv, hy, hy, hs',
    coverMap_diagFamily hζ hc ρ hJ s hs hcoeff hTor, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul]
  rw [show diagonalMatrixUnits K ![c⁻¹ * (t 1)⁻¹, c * (t 0)⁻¹] *
      GeneralLinear.permutation 2 K Fin.revPerm * diagonalMatrixUnits K t *
        (GeneralLinear.permutation 2 K Fin.revPerm)⁻¹ * diagonalMatrixUnits K ![c, c⁻¹] = 1 by
    rw [← diag_weyl_diag_eq_one t c]
    group]
  exact map_one _

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
