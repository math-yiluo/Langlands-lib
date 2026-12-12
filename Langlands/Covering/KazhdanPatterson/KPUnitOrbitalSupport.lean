import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.DeterminantPadding
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement
import Langlands.Group.GL.IntegralConjugatePower

/-! # The central support of the Hecke unit orbital integrals -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup exists_conj_mem_integralSubgroup_of_pow)
open MeasureTheory
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open Langlands.TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction
  twistedOrbitFunction_mk)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section Algebra

variable {F A : Type*} [Field F] [CommGroup A] {r n : ℕ} (O : Subring F)

local notation "G" => GeneralLinear r F
local notation "K" => integralSubgroup (Fin r) O

/-- A scalar multiple of `ξ` is conjugate to a matrix with integral entries and inverse. -/
def HasIntegralScalarConjugate (ξ : G) : Prop :=
  ∃ (s : Fˣ) (x : G), x⁻¹ * (scalar s * ξ) * x ∈ K

private theorem scalar_mem_integral_of_unit {u : Fˣ} (hu : u ∈ O.toSubmonoid.units) :
    (scalar u : G) ∈ K := by
  have hentry (s : Fˣ) (hs : (s : F) ∈ O) (i j : Fin r) : (scalar s : G) i j ∈ O := by
    by_cases h : i = j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, h, hs]
  rw [GeneralLinearGroup.mem_integralSubgroup,
    show (scalar u : G)⁻¹ = scalar u⁻¹ from (map_inv scalar u).symm]
  exact ⟨hentry u hu.1, hentry u⁻¹ hu.2⟩

private theorem scalar_factor_of_power_relation {c : ℤ} {ξ x k : G} {a v : Fˣ}
    (hk : k ∈ K) (hx : x⁻¹ * ξ ^ n * x = k * scalar a)
    (hv : v ^ n = a ^ ((r : ℤ) - 1 + 2 * r * c)) :
    ∃ b u : Fˣ, u ∈ O.toSubmonoid.units ∧ a = b ^ n * u := by
  have hdet := congrArg (determinant (n := r) (R := F)) hx
  simp only [map_mul, map_inv, map_pow, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    at hdet
  have ha : a ^ r = determinant ξ ^ n / determinant k := by
    calc
      a ^ r = (determinant k * a ^ r) / determinant k := by
        rw [mul_comm, mul_div_cancel_right]
      _ = _ := by
        rw [← hdet, mul_right_comm (determinant x)⁻¹, inv_mul_cancel, one_mul]
  let d : ℤ := 2 * c + 1
  let b := determinant ξ ^ d / v
  let u := (determinant k ^ d)⁻¹
  refine ⟨b, u, O.toSubmonoid.units.inv_mem
    (O.toSubmonoid.units.zpow_mem (determinant_mem_unitSubgroup O hk) d), ?_⟩
  calc
    a = a ^ ((r : ℤ) * d) / a ^ ((r : ℤ) - 1 + 2 * r * c) := by
      rw [div_eq_mul_inv, ← zpow_sub,
        show (r : ℤ) * d - (r - 1 + 2 * r * c) = 1 by dsimp [d]; ring, zpow_one]
    _ = b ^ n * u := by
      rw [zpow_mul, zpow_natCast, ha, ← hv, div_zpow]
      have hpow : (determinant ξ ^ n) ^ d = (determinant ξ ^ d) ^ n := by
        rw [← zpow_natCast (determinant ξ) n, ← zpow_mul, mul_comm (n : ℤ) d, zpow_mul,
          zpow_natCast]
      rw [hpow, show b = determinant ξ ^ d / v from rfl, div_pow]
      simp only [u, div_eq_mul_inv]
      exact mul_right_comm _ _ _

/-- If the `n`-th power has a conjugate which is an integral matrix times the projection
of a central element, then `ξ` has an integral conjugate up to scalar. -/
theorem hasIntegralScalarConjugate_of_cover_center [IsPrincipalIdealRing O] [IsFractionRing O F]
    (σ : CentralTwoCocycle G A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) =
      torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hcast : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a)
    {ξ x k : G} (hk : k ∈ K) {z : σ.Extension} (hz : z ∈ Subgroup.center σ.Extension)
    (hx : x⁻¹ * ξ ^ n * x = k * projection σ z) :
    HasIntegralScalarConjugate O ξ := by
  by_cases hr : 0 < r
  · obtain ⟨a, ha, v, hv⟩ :=
      (cover_mem_center_iff_scalar_power σ H c hσ hr hskew n hcast hA hrad z).1 hz
    change x⁻¹ * ξ ^ n * x = k * z.right at hx
    rw [ha] at hx
    obtain ⟨b, u, hu, rfl⟩ := scalar_factor_of_power_relation O hk hx hv
    have hcomm (s : Fˣ) (g : G) : Commute (scalar s) g :=
      Matrix.GeneralLinearGroup.scalar_commute s g
    have hpow : (x⁻¹ * (scalar b⁻¹ * ξ) * x) ^ n ∈ K := by
      let f := MulAut.conj x⁻¹
      have hsc : f (scalar (b ^ n)⁻¹) = scalar (b ^ n)⁻¹ := by
        rw [show f (scalar (b ^ n)⁻¹) = x⁻¹ * scalar (b ^ n)⁻¹ * x by
          simp only [f, MulAut.conj_apply, inv_inv],
          ← (hcomm _ x⁻¹).eq, mul_assoc, inv_mul_cancel, mul_one]
      have hξn : f (ξ ^ n) = k * scalar (b ^ n * u) := by
        simpa only [f, MulAut.conj_apply, inv_inv] using hx
      rw [← show f (scalar b⁻¹ * ξ) = x⁻¹ * (scalar b⁻¹ * ξ) * x by
        simp only [f, MulAut.conj_apply, inv_inv],
        ← map_pow f, (hcomm b⁻¹ ξ).mul_pow, ← map_pow scalar, inv_pow, map_mul f, hsc, hξn,
        map_mul scalar, ← mul_assoc (scalar (b ^ n)⁻¹) k, (hcomm (b ^ n)⁻¹ k).eq,
        mul_assoc k, map_inv scalar, inv_mul_cancel_left]
      exact (integralSubgroup (Fin r) O).mul_mem hk (scalar_mem_integral_of_unit O hu)
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hcast (by simp [h]))
    obtain ⟨y, hy⟩ := exists_conj_mem_integralSubgroup_of_pow O _ hn hpow
    refine ⟨b⁻¹, x * y, ?_⟩
    simpa only [_root_.mul_inv_rev, mul_assoc] using hy
  · obtain rfl : r = 0 := by omega
    exact ⟨1, 1, by simp⟩

end Algebra

section LocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "O" => FML.ringOfIntegers F
local notation "K" => integralSubgroup (Fin r) O

/-- Outside the classes represented in `K` up to scalar, both unit orbital integrals vanish. -/
theorem kpHeckeIntegralIdentity_unit_of_no_integralScalarConjugate
    (σ : CentralTwoCocycle G (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) =
      torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a)
    {χ : Fˣ →* ℂˣ} {χt : Subgroup.center σ.Extension →* ℂˣ}
    {φ : G → ℂ} {φt : σ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction K scalar χ 1 1 φ)
    (hφt : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt)
    {ξ : G} {δ : σ.Extension} (hδ : projection σ δ = ξ ^ n)
    (hξ : ¬ HasIntegralScalarConjugate O ξ) :
    KPHeckeIntegralIdentity σ φ φt ξ δ := by
  intro ν _ _
  have hbase (x : G) : φ (x⁻¹ * ξ * x) = 0 := by
    refine hφ.2 _ ?_
    rintro ⟨k₁, hk₁, k₂, hk₂, a, ha⟩
    apply hξ
    refine ⟨a⁻¹, x, ?_⟩
    have hmove : x⁻¹ * (scalar a⁻¹ * ξ) * x = scalar a⁻¹ * (x⁻¹ * ξ * x) := by
      simp only [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute a⁻¹ x⁻¹]
    rw [hmove, ha, mul_one, ← mul_assoc (scalar a⁻¹) (k₁ * scalar a),
      ← mul_assoc (scalar a⁻¹) k₁, Matrix.GeneralLinearGroup.scalar_commute a⁻¹ k₁,
      mul_assoc k₁, ← map_mul scalar, inv_mul_cancel, map_one, mul_one]
    exact (integralSubgroup (Fin r) O).mul_mem hk₁ hk₂
  have hcover (x : G) : φt ((sectionMap σ x)⁻¹ * δ * sectionMap σ x) = 0 := by
    refine hφt.2 _ ?_
    rintro ⟨l₁, ⟨k₁, rfl⟩, l₂, ⟨k₂, rfl⟩, z, hz⟩
    have hx := congrArg (projection σ) hz
    simp only [map_mul, mul_one, map_inv, projection_sectionMap, hδ, D.projects] at hx
    change x⁻¹ * ξ ^ n * x = k₁.val * projection σ z.val * k₂.val at hx
    have hc : projection σ z.val * k₂.val = k₂.val * projection σ z.val :=
      (σ.right_mem_center z.property).comm k₂.val |>.eq
    rw [mul_assoc k₁.val, hc, ← mul_assoc k₁.val] at hx
    have hk (k : D.base) : k.val ∈ K := hD.1 ▸ k.property
    exact hξ (hasIntegralScalarConjugate_of_cover_center O σ H c hσ hskew hn hA hrad
      ((integralSubgroup (Fin r) O).mul_mem (hk k₁) (hk k₂)) z.property hx)
  have ho : orbitalIntegral ξ ν φ = 0 := by
    have hf : twistedOrbitFunction (MonoidHom.id G) ξ φ = 0 := by
      funext q
      refine Quotient.inductionOn q fun x => ?_
      simpa only [twistedOrbitFunction_mk, MonoidHom.id_apply, Pi.zero_apply] using hbase x
    simp only [orbitalIntegral, twistedOrbitalIntegral, hf, Pi.zero_apply, integral_zero]
  have ht : coverOrbitalIntegral σ ξ δ ν φt = 0 := by
    rw [coverOrbitalIntegral]
    simp only [hcover, integral_zero]
  rw [ho, ht, mul_zero, mul_zero]

end LocalField

end Langlands.KazhdanPatterson
