import Langlands.BaseChange.PadicSubfieldNormalization
import Langlands.BushnellKutzko.MinimalElementInvariants
import Langlands.Galois.Local.UnramifiedCriterionProof

/-! # Minimal elements in the coordinates of subfield orbital descent -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IsDiscreteValuationRing IsLocalRing ValuativeRel Weil.Local

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{v} p)
  [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
  [FiniteDimensional F.Carrier L.Carrier]

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

local notation "eFL" => subfieldRamificationIndex F.Carrier L.Carrier

/-- The integral-closure ramification index divides the relative field degree. -/
theorem padicSubfieldRamificationIndex_dvd_finrank :
    eFL ∣ Module.finrank F.Carrier L.Carrier := by
  let TF := F.canonicalTopologicalData
  let TL := L.canonicalTopologicalData
  let ι := IsScalarTower.toAlgHom (Padic p) F.Carrier L.Carrier
  let f := extensionResidueDegree F L ι
  have hdeg : extensionDegree F L ι = Module.finrank F.Carrier L.Carrier :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos
      ((finrank_mul_extensionDegree F L ι).trans
        (Module.finrank_mul_finrank (Padic p) F.Carrier L.Carrier).symm)
  have hr := PadicField.ramificationIndex_mul_extensionResidueDegree F L ι
  rw [hdeg] at hr
  change TL.ramificationIndex * f = Module.finrank F.Carrier L.Carrier * TF.ramificationIndex at hr
  have he : TF.ramificationIndex * eFL = TL.ramificationIndex :=
    subfieldRamificationIndex_mul_padicRamificationIndex F L
  refine ⟨f, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left TF.ramificationIndex_pos
  rw [mul_comm TF.ramificationIndex (Module.finrank F.Carrier L.Carrier), ← hr, ← he, mul_assoc]

/-- A degree less than the residue characteristic gives the tame coprimality
condition used in the subfield parahoric descent. -/
theorem padicSubfieldRamificationIndex_coprime_of_finrank_lt
    (h : Module.finrank F.Carrier L.Carrier < p) : Nat.Coprime p eFL :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hpe =>
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos h)
      (hpe.trans (padicSubfieldRamificationIndex_dvd_finrank F L))

/-- For a fixed base uniformizer and a minimal element of a p-adic extension,
the unit in its uniformizer decomposition and the normalized power with
generating residue can be chosen with the canonical order as their exponent. -/
def PadicMinimalElementParahoricDataStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{v} p)
    [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
    [FiniteDimensional F.Carrier L.Carrier]
    (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π) (δ : L.Carrierˣ),
    IsMinimalOver F.Carrier L.Carrier (δ : L.Carrier) →
    let e := subfieldRamificationIndex F.Carrier L.Carrier
    let d := L.canonicalTopologicalData.ord (δ : L.Carrier)
    ∃ (ϖ : subfieldIntegers F.Carrier L.Carrier) (hϖ : Irreducible ϖ)
      (b a : (subfieldIntegers F.Carrier L.Carrier)ˣ),
    δ = subfieldIntegerUnits L.Carrier b * subfieldIntegerUnit L.Carrier hϖ.ne_zero ^ d ∧
      δ ^ (e : ℤ) * baseIntegerUnit L.Carrier hπ.ne_zero ^ (-d) =
        subfieldIntegerUnits L.Carrier a ∧
      (letI := subfieldIntegers_isDiscreteValuationRing F.Carrier L.Carrier
       Algebra.adjoin F.canonicalTopologicalData.Integers
         {residue (subfieldIntegers F.Carrier L.Carrier) (a : subfieldIntegers F.Carrier L.Carrier)} = ⊤) ∧
      Int.gcd d (e : ℤ) = 1

set_option maxHeartbeats 1300000 in
/-- Proof of `PadicMinimalElementParahoricDataStatement`. -/
theorem padicMinimalElementParahoricData : PadicMinimalElementParahoricDataStatement.{u, v} := by
  intro p _ F L _ _ _ π hπ δ hmin e d
  let R := subfieldIntegers F.Carrier L.Carrier
  let : IsDiscreteValuationRing R := subfieldIntegers_isDiscreteValuationRing F.Carrier L.Carrier
  let : IsFractionRing R L.Carrier := subfieldIntegers_isFractionRing F.Carrier L.Carrier
  let TL := L.canonicalTopologicalData
  obtain ⟨-, ν, hν, hc, π₀, -, hspan, a₀, ha₀, hres⟩ := hmin
  have hνd : ν = d := WithTop.coe_injective
    (hν.symm.trans (subfieldNormalizedValuation_eq_padicOrd F L δ (Units.ne_zero δ)))
  subst ν
  have hπ₀ : Irreducible π₀ := (irreducible_iff_uniformizer π₀).mpr hspan.symm
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, b, hb⟩ := subfieldUnit_factorization L.Carrier hϖ δ
  have hϖord : TL.ord (ϖ : L.Carrier) = 1 :=
    ord_coe_of_irreducible L ((MulEquiv.irreducible_iff (padicSubfieldIntegerEquiv F L)).mpr hϖ)
  have hϖ₀ : (ϖ : L.Carrier) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hb₀ : ((b : R) : L.Carrier) ≠ 0 := Units.ne_zero (subfieldIntegerUnits L.Carrier b)
  have hdn : d = n := by
    have h := congrArg (fun x : L.Carrierˣ => (x : L.Carrier)) hb
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, subfieldIntegerUnit_val] at h
    change (δ : L.Carrier) = ((b : R) : L.Carrier) * (ϖ : L.Carrier) ^ n at h
    change TL.ord (δ : L.Carrier) = n
    rw [h, TL.ord_mul hb₀ (zpow_ne_zero n hϖ₀),
      ord_subfieldIntegerUnit F L b, TL.ord_zpow, hϖord, mul_one, zero_add]
  subst n
  obtain ⟨v, hπφ⟩ := baseUniformizer_factorization F.Carrier L.Carrier hπ hϖ
  let ρ := subfieldIntegerUnit L.Carrier hϖ.ne_zero
  let η : Rˣ →* L.Carrierˣ := subfieldIntegerUnits L.Carrier
  have hbase : baseIntegerUnit L.Carrier hπ.ne_zero = η v * ρ ^ (e : ℤ) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, zpow_natCast]
    exact congrArg (fun x : R => (x : L.Carrier)) hπφ
  let a := b ^ (e : ℤ) * v ^ (-d)
  have ha : δ ^ (e : ℤ) * baseIntegerUnit L.Carrier hπ.ne_zero ^ (-d) = η a := by
    change δ ^ (e : ℤ) * baseIntegerUnit L.Carrier hπ.ne_zero ^ (-d) =
      η (b ^ (e : ℤ) * v ^ (-d))
    rw [hb, hbase, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, map_mul, map_zpow, map_zpow]
    calc
      _ = (η b ^ (e : ℤ) * η v ^ (-d)) * (ρ ^ (d * e) * ρ ^ ((e : ℤ) * (-d))) := by
        change (η b ^ (e : ℤ) * ρ ^ (d * e)) * (η v ^ (-d) * ρ ^ ((e : ℤ) * (-d))) = _
        ac_rfl
      _ = _ := by
        rw [← zpow_add, show d * (e : ℤ) + (e : ℤ) * (-d) = 0 by ring, zpow_zero, mul_one]
  obtain ⟨w, hw⟩ := associated_of_irreducible (𝒪[F.Carrier]) hπ₀ hπ
  have hwF : (π : F.Carrier) = (π₀ : F.Carrier) * ((w : 𝒪[F.Carrier]) : F.Carrier) :=
    (congrArg Subtype.val hw).symm
  have haF : ((a : R) : L.Carrier) =
      (δ : L.Carrier) ^ e * algebraMap F.Carrier L.Carrier (π : F.Carrier) ^ (-d) := by
    have h := congrArg (fun x : L.Carrierˣ => (x : L.Carrier)) ha.symm
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      baseIntegerUnit_val, zpow_natCast] at h
    exact h
  have hwL (j : ℤ) : algebraMap (𝒪[F.Carrier]) L.Carrier ((w ^ j : 𝒪[F.Carrier]ˣ) : 𝒪[F.Carrier]) =
      algebraMap F.Carrier L.Carrier ((w : 𝒪[F.Carrier]) : F.Carrier) ^ j := by
    change ((Units.map (algebraMap (𝒪[F.Carrier]) L.Carrier).toMonoidHom (w ^ j) : L.Carrierˣ) :
      L.Carrier) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    congr 1
  have haRa₀ : (a : R) =
      algebraMap (𝒪[F.Carrier]) R ((w ^ (-d) : 𝒪[F.Carrier]ˣ) : 𝒪[F.Carrier]) * a₀ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, hwL, haF, ha₀, hwF, map_mul, mul_zpow]
    ring
  have ha₀Ra : a₀ =
      algebraMap (𝒪[F.Carrier]) R ((w ^ d : 𝒪[F.Carrier]ˣ) : 𝒪[F.Carrier]) * a := by
    rw [haRa₀, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, map_one, one_mul]
  refine ⟨ϖ, hϖ, b, a, hb, ha, ?_, ?_⟩
  · have h := residue_adjoin_eq_top_of_mk L.Carrier a₀ hres
    rw [eq_top_iff, ← h]
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, ha₀Ra, map_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
  · simpa only [Int.gcd_def, Int.natAbs_natCast] using hc.gcd_eq_one

end Langlands.BaseChange
