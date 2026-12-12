import Langlands.Covering.KazhdanPatterson.KPUnitOrbitalSupport
import Langlands.Covering.KazhdanPatterson.KPOddStarScalar
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.BaseChange.CentralScalarTranslation

/-! # Integral test functions for the unit orbital identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap)
open MeasureTheory QuotientIntegration TraceFormula

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "O" => FML.ringOfIntegers F
local notation "K" => integralSubgroup (Fin r) O

open Classical in
/-- The characteristic function of the integral subgroup of the general linear group. -/
def kpIntegralUnitFunction (g : G) : ℂ :=
  if g ∈ K then 1 else 0

open Classical in
/-- The unit test function supported over the base subgroup of a local splitting. Its value on
the split lift is one, and the inverse coefficient character gives its values on other lifts. -/
def kpCoveredIntegralUnitFunction (σ : CentralTwoCocycle G (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : rootsOfUnity n F →* ℂˣ)
    (g : σ.Extension) : ℂ :=
  if h : projection σ g ∈ D.base then
    let k : D.base := ⟨projection σ g, h⟩
    (((ε (g * (D.lift k)⁻¹).left)⁻¹ : ℂˣ) : ℂ)
  else 0

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem det_mem_unitGroup_of_mem_integral {g : G} (hg : g ∈ K) :
    determinant g ∈ FML.unitGroup F :=
  (mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup O hg)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_mem_integral_of_unit_det_mul (hr : 0 < r) {k : G} {a : Fˣ}
    (hk : k ∈ K) (hdet : determinant (k * scalar a) ∈ FML.unitGroup F) :
    scalar a ∈ K := by
  have ha : a ^ r ∈ FML.unitGroup F := by
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
    have h := (FML.unitGroup F).mul_mem
      ((FML.unitGroup F).inv_mem (det_mem_unitGroup_of_mem_integral hk)) hdet
    rwa [inv_mul_cancel_left] at h
  rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff]
  exact fun _ => mem_unitGroup_of_pow_mem hr.ne' ha

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- On matrices with unit determinant, a spherical unit function agrees with the characteristic
function of the integral subgroup. -/
theorem eq_kpIntegralUnitFunction_of_unit_det (hr : 0 < r)
    {χ : Fˣ →* ℂˣ} {φ : G → ℂ} (hφ : IsSphericalCosetFunction K scalar χ 1 1 φ)
    {g : G} (hdet : determinant g ∈ FML.unitGroup F) :
    φ g = kpIntegralUnitFunction g := by
  classical
  by_cases hg : g ∈ K
  · rw [kpIntegralUnitFunction, ite_eq_left hg]
    simpa only [map_one, inv_one, mul_one, Units.val_one] using
      hφ.1 g hg 1 (Subgroup.one_mem _) 1
  · rw [kpIntegralUnitFunction, ite_eq_right hg]
    apply hφ.2
    rintro ⟨k₁, hk₁, k₂, hk₂, a, ha⟩
    rw [mul_one, mul_assoc k₁, Matrix.GeneralLinearGroup.scalar_commute a k₂,
      ← mul_assoc k₁] at ha
    have hk : k₁ * k₂ ∈ K := Subgroup.mul_mem _ hk₁ hk₂
    have haK := scalar_mem_integral_of_unit_det_mul hr hk (ha ▸ hdet)
    exact hg (by rw [ha]; exact Subgroup.mul_mem _ hk haK)

/-- On lifts with unit determinant, the spherical unit on the cover is obtained from the compact
splitting and the inverse coefficient character. -/
theorem eq_kpCoveredIntegralUnitFunction_of_unit_det
    (σ : CentralTwoCocycle G (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
    (ε : rootsOfUnity n F →* ℂˣ) (hr : 0 < r) (hn : (n : F) ≠ 0)
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {χt : Subgroup.center σ.Extension →* ℂˣ}
    (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε a)
    {φt : σ.Extension → ℂ}
    (hφt : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt)
    {g : σ.Extension} (hdet : determinant (projection σ g) ∈ FML.unitGroup F) :
    φt g = kpCoveredIntegralUnitFunction σ D ε g := by
  classical
  by_cases hg : projection σ g ∈ D.base
  · let k : D.base := ⟨projection σ g, hg⟩
    let b := g * (D.lift k)⁻¹
    let z : Subgroup.center σ.Extension := ⟨inl σ b.left, σ.inl_mem_center b.left⟩
    have hb : projection σ b = 1 := by
      rw [map_mul, map_inv, D.projects]
      exact mul_inv_cancel g.right
    have hz : z.val = b := NormalizedTwoCocycle.Extension.ext rfl hb.symm
    have hrep : g = D.lift k * 1 * z.val * 1 := by
      rw [mul_one, mul_one, Subgroup.mem_center_iff.mp z.property (D.lift k),
        hz, mul_assoc, inv_mul_cancel, mul_one]
    have h := hφt.1 _ (show D.lift k ∈ D.lift.range from ⟨k, rfl⟩) 1 D.lift.range.one_mem z
    rw [Subgroup.subtype_apply, ← hrep, one_mul, show χt z = ε b.left from hε _] at h
    rw [kpCoveredIntegralUnitFunction, dite_eq_left hg]
    exact h
  · rw [kpCoveredIntegralUnitFunction, dite_eq_right hg]
    apply hφt.2
    rintro ⟨k₁, ⟨l₁, rfl⟩, k₂, ⟨l₂, rfl⟩, z, he⟩
    have hz := σ.right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, ha⟩ := hz
    have h := congrArg (projection σ) he
    simp only [map_mul, mul_one, D.projects, Subgroup.subtype_apply] at h
    change projection σ g = l₁.val * (projection σ z.val) * l₂.val at h
    change scalar a = projection σ z.val at ha
    rw [← ha, mul_assoc, Matrix.GeneralLinearGroup.scalar_commute a l₂.val, ← mul_assoc] at h
    have hk (l : D.base) : l.val ∈ K := hD.1 ▸ l.property
    have hK : l₁.val * l₂.val ∈ K := Subgroup.mul_mem _ (hk l₁) (hk l₂)
    have haK := scalar_mem_integral_of_unit_det_mul hr hK (h ▸ hdet)
    apply hg
    change projection σ g ∈ D.base.toSubgroup
    rw [hD.1]
    rw [h]
    exact Subgroup.mul_mem _ hK haK

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem determinant_conj (x g : G) : determinant (x⁻¹ * g * x) = determinant g := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

/-- At an integral base point one can use the test functions supported on the integral subgroup
and its full preimage in the cover. The same quotient measure occurs on both sides. -/
theorem kpHeckeIntegralIdentity_unit_iff_integralUnitFunctions
    (σ : CentralTwoCocycle G (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
    (ε : rootsOfUnity n F →* ℂˣ) (hr : 0 < r) (hn : (n : F) ≠ 0)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {χ : Fˣ →* ℂˣ} {χt : Subgroup.center σ.Extension →* ℂˣ}
    (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε a)
    {φ : G → ℂ} {φt : σ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction K scalar χ 1 1 φ)
    (hφt : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt)
    {g : G} (hg : g ∈ K) {δ : σ.Extension} (hδ : projection σ δ = g ^ n) :
    KPHeckeIntegralIdentity σ φ φt g δ ↔
      KPHeckeIntegralIdentity σ kpIntegralUnitFunction (kpCoveredIntegralUnitFunction σ D ε) g δ := by
  have hdet := det_mem_unitGroup_of_mem_integral hg
  have ho (ν : Measure (LeftQuotient (BaseChange.glCentralizer g))) :
      orbitalIntegral g ν φ = orbitalIntegral g ν kpIntegralUnitFunction := by
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h x =>
      change φ (x⁻¹ * g * x) = kpIntegralUnitFunction (x⁻¹ * g * x)
      exact eq_kpIntegralUnitFunction_of_unit_det hr hφ (by rwa [determinant_conj])
  have ht (ν : Measure (LeftQuotient (BaseChange.glCentralizer g))) :
      coverOrbitalIntegral σ g δ ν φt = coverOrbitalIntegral σ g δ ν
        (kpCoveredIntegralUnitFunction σ D ε) := by
    apply integral_congr_ae
    filter_upwards with q
    apply eq_kpCoveredIntegralUnitFunction_of_unit_det σ D ε hr hn hD hε hφt
    rw [map_mul (projection σ), map_mul (projection σ), map_inv (projection σ),
      projection_sectionMap, hδ, determinant_conj, map_pow]
    exact (FML.unitGroup F).pow_mem hdet n
  simp only [KPHeckeIntegralIdentity, ho, ht]

/-- In odd degree it suffices to prove the unit orbital identity for the normalized integral
test functions and integral matrices whose powers are regular semisimple. -/
theorem kpHeckeIntegralIdentity_unit_of_integralUnitFunctions_of_odd
    (hr : 0 < r) (hn : (n : F) ≠ 0) (hodd : Odd n)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a) :
    let τ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ (Dτ : LocalSplitData (projection τ)), IsKPNormalizedIntegralSplitData τ Dτ hn →
    ∀ (ε : rootsOfUnity n F →* ℂˣ) (χ : Fˣ →* ℂˣ) (χt : Subgroup.center τ.Extension →* ℂˣ),
    (∀ a, χt ⟨inl τ a, τ.inl_mem_center a⟩ = ε a) →
    (∀ a, χt ⟨scalarPowerLift τ n a, scalarPowerLift_mem_center τ n hA a⟩ = χ a) →
    (∀ g ∈ K, JacquetLanglands.IsRegularSemisimple (g ^ n) →
        KPHeckeIntegralIdentity τ kpIntegralUnitFunction (kpCoveredIntegralUnitFunction τ Dτ ε)
          g (kpTwistedStarMap hn κ H c g)) →
    ∀ (φ : G → ℂ) (φt : τ.Extension → ℂ),
    IsSphericalCosetFunction K scalar χ 1 1 φ →
    IsSphericalCosetFunction Dτ.lift.range (Subgroup.center τ.Extension).subtype χt 1 1 φt →
    ∀ ξ : G, JacquetLanglands.IsRegularSemisimple (ξ ^ n) →
      KPHeckeIntegralIdentity τ φ φt ξ (kpTwistedStarMap hn κ H c ξ) := by
  intro τ hτ Dτ hDτ ε χ χt hε hχ hInt φ φt hφ hφt ξ hξ
  by_cases hs : HasIntegralScalarConjugate O ξ
  · obtain ⟨a, x, hx⟩ := hs
    apply kpHeckeIntegralIdentity_unit_of_scalar_mul_of_odd hn hodd κ H c hA hτ a ξ
      K Dτ.lift.range φ φt χ χt (hχ a) hφ hφt
    apply kpHeckeIntegralIdentity_of_conj hn κ H c x (scalar a * ξ) φ φt
    apply (kpHeckeIntegralIdentity_unit_iff_integralUnitFunctions τ Dτ ε hr hn hDτ
      hε hφ hφt hx (projection_kpTwistedStarMap hn κ H c _)).2
    apply hInt _ hx
    have hcomm : Commute (scalar a) ξ := Matrix.GeneralLinearGroup.scalar_commute a ξ
    have hpow : (scalar a * ξ) ^ n = scalar (a ^ n) * ξ ^ n := by
      rw [hcomm.mul_pow, map_pow]
    have hconjpow : (x⁻¹ * (scalar a * ξ) * x) ^ n = x⁻¹ * (scalar a * ξ) ^ n * x := by
      simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := scalar a * ξ) (i := n))
    rw [hconjpow, hpow]
    exact BaseChange.isRegularSemisimple_conj (BaseChange.isRegularSemisimple_scalar_mul hξ _) x
  · exact kpHeckeIntegralIdentity_unit_of_no_integralScalarConjugate τ Dτ hn hDτ H c hτ hskew
      hA hrad hφ hφt (projection_kpTwistedStarMap hn κ H c ξ) hs

end Langlands.KazhdanPatterson
