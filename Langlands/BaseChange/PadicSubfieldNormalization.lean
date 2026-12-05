import Langlands.BushnellKutzko.ConductorUpperBound
import Langlands.BushnellKutzko.SubfieldIntegerArithmetic
import Langlands.BushnellKutzko.SubfieldValuationShifts
import Langlands.ClassFieldTheory.Local.NormOrderProof

/-! # Integral closure and canonical orders in a tower of p-adic fields -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IsDiscreteValuationRing IsLocalRing ValuativeRel

universe u v

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{v} p)
  [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]

private theorem subfieldIntegers_eq_padicIntegers :
    (subfieldIntegers F.Carrier L.Carrier).toSubring = (valuation L.Carrier).integer := by
  ext x
  let A := (valuation (Padic p)).integer
  let := F.canonicalTopologicalData.integerAlgebra
  let : Algebra A L.Carrier := Algebra.compHom L.Carrier (algebraMap A (Padic p))
  let : IsScalarTower A 𝒪[F.Carrier] L.Carrier := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (Padic p) L.Carrier (a : Padic p) =
      algebraMap F.Carrier L.Carrier (algebraMap (Padic p) F.Carrier (a : Padic p))
    exact IsScalarTower.algebraMap_apply (Padic p) F.Carrier L.Carrier (a : Padic p)
  let : Module.Finite A 𝒪[F.Carrier] := F.canonicalTopologicalData.integers_finite
  change IsIntegral 𝒪[F.Carrier] x ↔ x ∈ L.canonicalTopologicalData.Integers
  rw [← L.canonicalTopologicalData.isIntegral_iff_mem_integers]
  exact ⟨isIntegral_trans x, fun h => h.tower_top⟩

/-- The integral closure of the lower integer ring is the canonical integer ring
of the upper field, by the identity on the underlying field elements. -/
def padicSubfieldIntegerEquiv : subfieldIntegers F.Carrier L.Carrier ≃+* 𝒪[L.Carrier] :=
  RingEquiv.subringCongr (subfieldIntegers_eq_padicIntegers F L)

@[simp]
theorem padicSubfieldIntegerEquiv_coe (x : subfieldIntegers F.Carrier L.Carrier) :
    (padicSubfieldIntegerEquiv F L x : L.Carrier) = x := rfl

private theorem ord_subfieldUniformizer {ϖ : subfieldIntegers F.Carrier L.Carrier}
    (hϖ : Irreducible ϖ) : L.canonicalTopologicalData.ord (ϖ : L.Carrier) = 1 :=
  ord_coe_of_irreducible L ((MulEquiv.irreducible_iff (padicSubfieldIntegerEquiv F L)).mpr hϖ)

/-- A unit of the integral closure has canonical order zero. -/
theorem ord_subfieldIntegerUnit (u : (subfieldIntegers F.Carrier L.Carrier)ˣ) :
    L.canonicalTopologicalData.ord ((u : subfieldIntegers F.Carrier L.Carrier) : L.Carrier) = 0 :=
  ord_coe_unit L (Units.map (padicSubfieldIntegerEquiv F L).toMonoidHom u)

variable [FiniteDimensional F.Carrier L.Carrier]

/-- On nonzero elements, the order from the integral closure is the canonical order. -/
theorem subfieldNormalizedValuation_eq_padicOrd (x : L.Carrier) (hx : x ≠ 0) :
    subfieldNormalizedValuation F.Carrier L.Carrier x =
      (L.canonicalTopologicalData.ord x : WithTop ℤ) := by
  classical
  let := subfieldIntegers_isDiscreteValuationRing F.Carrier L.Carrier
  let := subfieldIntegers_isFractionRing F.Carrier L.Carrier
  let T := L.canonicalTopologicalData
  have hord {ϖ : subfieldIntegers F.Carrier L.Carrier} (hϖ : Irreducible ϖ)
      (n : ℤ) (u : (subfieldIntegers F.Carrier L.Carrier)ˣ)
      (h : x = (ϖ : L.Carrier) ^ n * (u : L.Carrier)) : T.ord x = n := by
    have hϖ₀ : (ϖ : L.Carrier) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    have hu₀ : (u : L.Carrier) ≠ 0 := Units.ne_zero (subfieldIntegerUnits L.Carrier u)
    rw [h, T.ord_mul (zpow_ne_zero _ hϖ₀) hu₀, T.ord_zpow,
      ord_subfieldUniformizer F L hϖ, ord_subfieldIntegerUnit F L u, mul_one, add_zero]
  have horders : {n : ℤ | ∃ ϖ : subfieldIntegers F.Carrier L.Carrier,
      ϖ ≠ 0 ∧ Ideal.span {ϖ} = subfieldMaximalIdeal F.Carrier L.Carrier ∧
      ∃ u : (subfieldIntegers F.Carrier L.Carrier)ˣ,
        x = (ϖ : L.Carrier) ^ n * (u : L.Carrier)} = {T.ord x} := by
    ext n
    constructor
    · rintro ⟨ϖ, -, hspan, u, hu⟩
      have hϖ : Irreducible ϖ := (irreducible_iff_uniformizer ϖ).mpr
        ((subfieldMaximalIdeal_eq F.Carrier L.Carrier).symm.trans hspan.symm)
      exact Set.mem_singleton_iff.mpr (hord hϖ n u hu).symm
    · intro hn
      obtain ⟨ϖ, hϖ⟩ := exists_irreducible (subfieldIntegers F.Carrier L.Carrier)
      obtain ⟨k, u, hu⟩ := subfieldUnit_factorization L.Carrier hϖ (Units.mk0 x hx)
      have h : x = (ϖ : L.Carrier) ^ k * (u : L.Carrier) := by
        have hval := congrArg (fun z : L.Carrierˣ => (z : L.Carrier)) hu
        rw [Units.val_mul, Units.val_zpow_eq_zpow_val] at hval
        change x = (u : L.Carrier) * (ϖ : L.Carrier) ^ k at hval
        exact hval.trans (mul_comm _ _)
      have hnk : n = k := (Set.mem_singleton_iff.mp hn).trans (hord hϖ k u h)
      exact ⟨ϖ, hϖ.ne_zero,
        hϖ.maximalIdeal_eq.symm.trans (subfieldMaximalIdeal_eq F.Carrier L.Carrier).symm,
        u, hnk ▸ h⟩
  rw [subfieldNormalizedValuation, ite_eq_right hx, horders, csSup_singleton]

/-- The relative ramification index from the integral closure converts the
absolute ramification index of the lower field into that of the upper field. -/
theorem subfieldRamificationIndex_mul_padicRamificationIndex :
    F.canonicalTopologicalData.ramificationIndex * subfieldRamificationIndex F.Carrier L.Carrier =
      L.canonicalTopologicalData.ramificationIndex := by
  let := subfieldIntegers_isDiscreteValuationRing F.Carrier L.Carrier
  obtain ⟨π, hπ⟩ := exists_irreducible 𝒪[F.Carrier]
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible (subfieldIntegers F.Carrier L.Carrier)
  obtain ⟨u, hu⟩ := baseUniformizer_factorization F.Carrier L.Carrier hπ hϖ
  have h : algebraMap F.Carrier L.Carrier (π : F.Carrier) =
      (u : L.Carrier) * (ϖ : L.Carrier) ^ subfieldRamificationIndex F.Carrier L.Carrier :=
    congrArg (fun z : subfieldIntegers F.Carrier L.Carrier => (z : L.Carrier)) hu
  let T := L.canonicalTopologicalData
  have hϖ₀ : (ϖ : L.Carrier) ≠ 0 := fun hz => hϖ.ne_zero (Subtype.ext hz)
  have hu₀ : (u : L.Carrier) ≠ 0 := Units.ne_zero (subfieldIntegerUnits L.Carrier u)
  have horder : T.ord (algebraMap F.Carrier L.Carrier (π : F.Carrier)) =
      subfieldRamificationIndex F.Carrier L.Carrier := by
    rw [h, T.ord_mul hu₀ (pow_ne_zero _ hϖ₀), ord_subfieldIntegerUnit F L u,
      ← zpow_natCast, T.ord_zpow, ord_subfieldUniformizer F L hϖ, mul_one, zero_add]
  have hrel := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap
    F L F.canonicalTopologicalData T (π : F.Carrier)
  rw [horder, ord_coe_of_irreducible F hπ, mul_one] at hrel
  exact_mod_cast hrel

/-- Integral-closure and canonical p-adic normalizations agree in a finite tower. -/
def PadicSubfieldNormalizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{v} p)
    [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
    [FiniteDimensional F.Carrier L.Carrier],
    (subfieldIntegers F.Carrier L.Carrier).toSubring = (valuation L.Carrier).integer ∧
    (∀ x : L.Carrier, x ≠ 0 → subfieldNormalizedValuation F.Carrier L.Carrier x =
      (L.canonicalTopologicalData.ord x : WithTop ℤ)) ∧
    F.canonicalTopologicalData.ramificationIndex * subfieldRamificationIndex F.Carrier L.Carrier =
      L.canonicalTopologicalData.ramificationIndex

/-- Proof of `PadicSubfieldNormalizationStatement`. -/
theorem padicSubfieldNormalization : PadicSubfieldNormalizationStatement.{u, v} := by
  intro p _ F L _ _ _
  exact ⟨subfieldIntegers_eq_padicIntegers F L, subfieldNormalizedValuation_eq_padicOrd F L,
    subfieldRamificationIndex_mul_padicRamificationIndex F L⟩

end Langlands.BaseChange
