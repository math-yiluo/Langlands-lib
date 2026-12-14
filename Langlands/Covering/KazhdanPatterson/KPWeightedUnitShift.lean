import Langlands.BaseChange.CyclicIntegralSlopeOrbital
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.Covering.KazhdanPatterson.KPRelativeUnitComparison

/-! # Weighted unit comparison by a principal-unit shift -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear Hecke MeasureTheory ValuativeRel BaseChange
open PadicField.TopologicalData QuotientIntegration RotationCosetTables Unramified
open JacquetLanglands TraceFormula BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicInductionLieParahoricShift
open scoped Classical

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
attribute [local instance high] leftQuotientMeasurableSpace

variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "L" => E.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "U" => E.canonicalTopologicalData
local notation "G" m:max => GeneralLinear (m + 1) K
local notation "J" m:max => standardMaximalCompact K (m + 1)

private theorem slope_of_integral {m : ℕ} (b : G m) (hb : b ∈ J m) (z : Kˣ) :
    scalar z * b ∈ compactSlopeSet (m + 1) z⁻¹ 1 := by
  simp only [compactSlopeSet, Set.mem_ofPred_eq, pow_one, map_inv, inv_mul_cancel_left]
  rw [← cyclicFullShape_J0] at hb
  constructor
  · intro j
    exact val_charpoly_coeff_le_one (x := b.val) (fun i l => (hb.1 i l).1) j
  · have h := IwahoriSliceTrace.valuation_det_of_mem_J0 hb
    rwa [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul] at h

private theorem det_order_of_slope {m : ℕ} {x : G m} {k : ℕ} {c : Kˣ}
    (hc : (T).ord (c : K) = -(k : ℤ)) (hs : x ∈ compactSlopeSet (m + 1) c 1) :
    (T).ord (determinant x : K) = ((k * (m + 1) : ℕ) : ℤ) := by
  have h := @determinantOrder_of_mem_compactSlopeSet K _ (T).valuativeRel (T).topology
    (T).localField (m + 1) c 1 k hc x hs
  rw [Nat.cast_one, one_mul] at h
  rw [Nat.cast_mul]
  exact h

private theorem orbit_on_out {M : Type*} [Group M] (χ : M →* Circle) (x : M)
    (hχ : ∀ b ∈ twistedCentralizer (MonoidHom.id M) x, χ b = 1) (φ : M → ℂ)
    (q : LeftQuotient (twistedCentralizer (MonoidHom.id M) x)) :
    weightedOrbitFunction χ x hχ φ q = (χ q.out : ℂ) * φ (q.out⁻¹ * x * q.out) := by
  exact (congrArg (weightedOrbitFunction χ x hχ φ) (Quotient.out_eq q).symm).trans
    (weightedOrbitFunction_mk χ x hχ φ q.out)

/-- A unit whose scalar shift is a uniformizer power times an integral regular matrix
is compared to the unweighted orbit on the support of that integral matrix. -/
def KPWeightedUnitShift (F E : PadicField.{u} p) [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier]
    [IsGalois F.Carrier E.Carrier] : Prop :=
  (T).ramificationIndex = (U).ramificationIndex →
  ∀ (κ : Kˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup K L →
    ∀ (m : ℕ), Module.finrank K L = m + 1 → ∀ {π : 𝒪[K]} (_ : Irreducible π)
      (k : ℕ) (η : K), valuation K (η - 1) < 1 →
      ∀ g u b : G m, u ∈ J m → b ∈ J m → IsRegularSemisimple b →
      u.val = η • (1 + (π : K) ^ k • b.val) →
      (∀ y : G m, y⁻¹ * b * y ∈ J m ↔ y⁻¹ * g * y ∈ J m) →
      (∀ y : G m, y⁻¹ * b * y ∈ J m → κ (determinant y) = 1) →
      ∀ ω : G m →* ℂˣ, (∀ y, (ω y : ℂ) = (κ (determinant y) : ℂ)) →
      ∀ A B : ℂ, A * ((-1 : ℂ) ^ ((m : ℤ) * k) *
        cyclicInducedSlopeScalingFactor (m + 1) 1 (T).residueCardinality (k * (m + 1))) = B →
      RelativeUnitComparison (J m) g u ω A B

set_option maxHeartbeats 1500000 in
theorem kpWeightedUnitShift [Algebra K L] [IsScalarTower (Padic p) K L]
    [FiniteDimensional K L] [IsGalois K L] : KPWeightedUnitShift F E := by
  intro he κ hκ hker m hd π hπ k η hη g u b hu hb hreg hshift hsupport hweight ω hω A B hAB
  let z := Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ) ^ k
  let x := scalar z * b
  have hx : u.val = η • (1 + x.val) := by
    change u.val = η • (1 + Matrix.scalar (Fin (m + 1)) (z : K) * b.val)
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]
    exact hshift
  have hxu : glCentralizer u = glCentralizer x :=
    twistedCentralizer_eq_of_eq_smul (ne_zero_of_val_sub_one_lt_one hη) hx
  intro C _ hCu hw ν hν hinv
  have hC : C = glCentralizer x := hCu.trans ((glCentralizer_eq_centralizer u).symm.trans hxu)
  subst hC
  have hw' : ∀ y ∈ glCentralizer x, (κ.comp determinant) y = 1 := by
    intro y hy
    apply Subtype.ext
    change (κ (determinant y) : ℂ) = (1 : ℂ)
    rw [← hω, hw y hy, Units.val_one]
  have hs := slope_of_integral F b hb z
  have hc : (T).ord (z⁻¹ : Kˣ) = -(k : ℤ) := by
    rw [Units.val_inv_eq_inv_val, (T).ord_inv]
    change -((T).ord ((π : K) ^ k)) = _
    rw [← zpow_natCast, (T).ord_zpow, ord_coe_of_irreducible F hπ, mul_one]
  have hdU : valuation K u.val.det = 1 := IwahoriSliceTrace.valuation_det_of_mem_J0
    ((cyclicFullShape_J0 F m).symm ▸ hu)
  let P := parahoricOrderSliceTest (cyclicFullShape m) (determinant x)
  let R := rotationCosetTest hπ (cyclicFullShape m) ((k : ℤ) * (m + 1 : ℕ))
  have h := cyclicIntegralSlopeOrbital F E he κ hκ hker m hd hπ k z⁻¹ (determinant x) hc
    (det_order_of_slope F hc hs) x (isRegularSemisimple_scalar_mul hreg z) hs ν hν hinv
  simp only [kappaOrbitalIntegral, dite_eq_left hw', weightedOrbitalIntegral] at h
  have hp (q : LeftQuotient (glCentralizer x)) : weightedOrbitFunction (κ.comp determinant) x hw' P q =
      (ω q.out : ℂ) * (if q.out⁻¹ * u * q.out ∈ J m then 1 else 0) := by
    rw [orbit_on_out, MonoidHom.comp_apply, hω]
    congr 1
    unfold P
    rw [parahoricOrderSliceTest_apply, cyclicFullShape_J0, Subgroup.relIndex_self, Nat.cast_one]
    apply if_congr _ rfl rfl
    rw [val_det_conj, show (determinant x : K) = x.val.det from rfl, eq_self, and_true, ← cyclicFullShape_J0, mem_J0_iff_inOrd_of_eq_smul hη
      (coe_conj_of_eq_smul hx q.out) (val_det_conj_of_val_det q.out hdU)]
  have hr (q : LeftQuotient (glCentralizer x)) : weightedOrbitFunction (κ.comp determinant) x hw' R q =
      (if q.out⁻¹ * g * q.out ∈ J m then 1 else 0) := by
    rw [orbit_on_out, MonoidHom.comp_apply, ← hsupport]
    unfold R
    rw [rotationCosetTest_apply, cyclicFullShape_J0, Subgroup.relIndex_self, Nat.cast_one,
      cyclicFullShape_rotation]
    have heq : (scalar z)⁻¹ * (q.out⁻¹ * x * q.out) = q.out⁻¹ * b * q.out := by
      unfold x
      rw [← mul_assoc q.out⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute z q.out⁻¹,
        mul_assoc (scalar z), mul_assoc (scalar z), inv_mul_cancel_left]
    rw [heq]
    split
    · rename_i hq
      rw [hweight _ hq, Circle.coe_one, one_mul]
    · rw [mul_zero]
  rw [← funext hp, ← funext hr, h, ← mul_assoc, hAB]

end Langlands.KazhdanPatterson
