import Langlands.Covering.KazhdanPatterson.KPTameStandardValues
import Langlands.Representation.Unramified.StandardHeckeSum
import Langlands.Representation.Conductor.EssentialExistenceReduction

/-! # The linear Cartan sum over minuscule representatives -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.TorusConjugateIntegral Conductor
open Unramified Unramified.MinusculeCosets Multiplicative ValuativeRel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (χ : Fˣ →* ℂˣ) (hu : ∀ a : Fˣ, GeneralLinear.scalar a ∈
    integralSubgroup (FML.ringOfIntegers F) r → χ a = 1)
  (i : Fin (r+2)) (hi : i.val ≤ r)

local notation "M" => linearSphericalModel hϖ χ hu
local notation "b" => kpStandardExponent i hi
local notation "K" => integralSubgroup (FML.ringOfIntegers F) r
local notation "G" => GeneralLinear (r+1) F
local notation "t" => subsetTorus ϖ (initialSegment r i)
local notation "A" => K ⧸ CoverSphericalModel.cartanStabilizer M b
local notation "kF" => IsLocalRing.ResidueField (FML.ringOfIntegers F)
local notation "J" => CosetIndex kF (r+1) (Fin.val i)
local notation "R" => labelledRep ϖ (residueClassLift (F := F))

theorem kpStandardExponent_val : (b).val = subsetExponent (initialSegment r i) := by
  funext j
  simp [kpStandardExponent, subsetExponent, initialSegment]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem linear_cartan_mk_eq_iff (k l : K) :
    (QuotientGroup.mk k : A) = QuotientGroup.mk l ↔
    (QuotientGroup.mk ((k : G) * t) : G ⧸ K) = QuotientGroup.mk ((l : G) * t) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, CoverSphericalModel.cartanStabilizer,
    show (M).n = 1 from rfl, one_smul, kpStandardExponent_val]
  change (k⁻¹ * l).val ∈ conjIntegral (valuation F) ϖ (subsetExponent (initialSegment r i)) ↔ _
  rw [mem_conjIntegral, and_iff_right (k⁻¹ * l).property, mul_inv_rev]
  simp only [subsetTorus, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

private theorem exists_minuscule_label (x : A) :
    ∃ α : J, (QuotientGroup.mk (R α) : G ⧸ K) = QuotientGroup.mk ((x.out : G) * t) := by
  have h := exists_labelledRep (σ := residueClassLift (F := F)) hϖ
    (fun _ hz => exists_residueClassLift_lt_one hz) (card_initialSegment r i)
    x.out.property (K).one_mem (mul_one ((x.out : G) * t)).symm
  exact h.imp fun _ he => QuotientGroup.eq.mpr he

/-- The Cartan quotient for a standard exponent is indexed by a subset and the
residue labels on its radical pairs. -/
def kpMinusculeEquiv : (A) ≃ (J) :=
  Equiv.ofBijective (fun x => (exists_minuscule_label hϖ χ hu i hi x).choose) (by
    let f (x : A) := (exists_minuscule_label hϖ χ hu i hi x).choose
    have he (x : A) : (QuotientGroup.mk (R (f x)) : G ⧸ K) = QuotientGroup.mk ((x.out : G) * t) :=
      (exists_minuscule_label hϖ χ hu i hi x).choose_spec
    constructor
    · intro x y h
      change f x = f y at h
      have hx := he x
      rw [h, he] at hx
      have hy := (linear_cartan_mk_eq_iff hϖ χ hu i hi y.out x.out).mpr hx
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hy
      exact hy.symm
    · intro α
      obtain ⟨k, hk, l, hl, hα⟩ := labelledRep_mem_doubleCoset (residueClassLift_mem (F := F))
        (card_initialSegment r i) α (ϖ := ϖ)
      let x : A := QuotientGroup.mk (⟨k, hk⟩ : K)
      have hx := (linear_cartan_mk_eq_iff hϖ χ hu i hi x.out ⟨k, hk⟩).mp (QuotientGroup.out_eq' x)
      have ha : (QuotientGroup.mk (R α) : G ⧸ K) = QuotientGroup.mk (k * t) := by
        rw [hα]
        exact QuotientGroup.mk_mul_of_mem _ hl
      exact ⟨x, labelledRep_unique hϖ (fun _ _ h => residueClassLift_eq_of_lt_one h)
        (QuotientGroup.eq.mp ((he x).trans hx)) (QuotientGroup.eq.mp ha)⟩)

/-- On a minuscule representative the upper unipotent part drops out, so only
the value of the parameter on the subset exponent remains. -/
theorem linear_cartanSum_minuscule (ω : Multiplicative (Fin (r+1) → ℤ) →* ℂˣ)
    (hw : ω (ofAdd 1) = χ ϖ) :
    (M).cartanSum b ω = ∑ᶠ α : J, (ω (ofAdd (subsetExponent α.1.1)) : ℂ) := by
  rw [← finsum_comp_equiv (kpMinusculeEquiv hϖ χ hu i hi)]
  apply finsum_congr
  intro x
  let α := kpMinusculeEquiv hϖ χ hu i hi x
  have hα : (R α)⁻¹ * ((x.out : G) * t) ∈ K :=
    QuotientGroup.eq.mp (exists_minuscule_label hϖ χ hu i hi x).choose_spec
  let k : K := ⟨_, hα⟩
  let u : upperUnipotent (r+1) F := ⟨_, radicalElement_mem_upperUnipotent α.1.1
    (liftCoeff residueClassLift α.1.1 α.2)⟩
  have he : (M).κ x.out * (M).t (ofAdd (b).val) =
      (M).nU u * (M).t (ofAdd (subsetExponent α.1.1)) * (M).ζ 1 * (M).κ k := by
    rw [map_one, mul_one, kpStandardExponent_val]
    exact (mul_inv_cancel_left (R α) ((x.out : G) * t)).symm
  rw [he, (M).sphericalVector_apply ω hw, map_one, one_mul]

end Langlands.KazhdanPatterson
