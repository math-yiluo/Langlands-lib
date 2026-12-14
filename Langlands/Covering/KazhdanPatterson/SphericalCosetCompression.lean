import Langlands.Covering.KazhdanPatterson.SphericalCosetOperator
import Langlands.BaseChange.DoubleCosetTwistedTrace
import Langlands.Representation.CompactCoefficient.SemisimplicityProof
import Langlands.Representation.Hecke.DoubleCosetSandwich

/-! # Compact and fixed-central-character coset operators -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open MeasureTheory Hecke BaseChange
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {G Z : Type*} [Group G] [Group Z] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {ζ : Z →* G} {χ : Z →* ℂˣ} (hz : ∀ c g, Commute (ζ c) g)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
  (hχ : ∀ c v, ρ (ζ c) v = (χ c : ℂ) • v)

local notation "U" => K.toSubgroup
local notation "M" => fixedVectors ρ K.toSubgroup
local notation "Q" => G ⧸ (K.toSubgroup ⊔ ζ.range)
local notation "S" => sphericalHeckeSubmodule K.toSubgroup ζ χ
local notation "Y" => sphericalCosetOperator K.toSubgroup hz hK K.isOpen ρ hχ
local notation "P" => Compact.averageMap ρ hρ K hK

/-- The factor relating a central cell sum to translation followed by averaging. -/
def sphericalCellFactor (φ : S) (t : G) : ℂ :=
  ((finite_support_on_quotient U hK K.isOpen φ.property).toFinset.card : ℂ) * φ.val t

include hz in
theorem sphericalCellFactor_ne_zero {φ : S} {t : G} (ht : φ.val t ≠ 0) :
    sphericalCellFactor K hK φ t ≠ 0 := by
  let x : Q := QuotientGroup.mk t
  apply mul_ne_zero _ ht
  apply Nat.cast_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  apply Finset.card_pos.mpr
  refine ⟨x, (Set.Finite.mem_toFinset _).mpr ?_⟩
  intro hx
  have he := sphericalSummand_eq_of_mk_eq U hz φ.property
    (IsSphericalHeckeFunction.inv_isRightSpherical U hz φ.property) (t⁻¹ * t⁻¹)
    (show (QuotientGroup.mk x.out : Q) = QuotientGroup.mk t from Quotient.out_eq x)
  change φ.val x.out = 0 at hx
  rw [hx, zero_mul, mul_assoc, inv_mul_cancel, mul_one, inv_inv] at he
  exact mul_ne_zero ht ht he.symm

include hχ in
private theorem cell_term {t : G} {a : ℂ} {φ : G → ℂ}
    (hf : IsSphericalCosetFunction U ζ χ t a φ) (v : M) (g : G) (hg : φ g ≠ 0) :
    φ g • P (ρ g v) = a • P (ρ t v) := by
  obtain ⟨k, hk, l, hl, c, rfl⟩ := not_not.mp (mt (hf.2 g) hg)
  rw [hf.1 _ hk _ hl c, map_mul, Module.End.mul_apply, show ρ l v = v from v.property ⟨l, hl⟩,
    map_mul, Module.End.mul_apply, hχ, map_smul, map_smul, map_mul, Module.End.mul_apply,
    CompactCoefficientSemisimplicity.averageMap_apply_rho ρ hρ K hK ⟨k, hk⟩, smul_smul,
    mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- The central cell operator is the compressed translation times a scalar
independent of the representation. -/
theorem sphericalCosetOperator_compression {φ : S} {t : G} {a : ℂ}
    (hf : IsSphericalCosetFunction U ζ χ t a φ.val) (v : M) :
    (Y φ v : V) = sphericalCellFactor K hK φ t • P (ρ t v) := by
  classical
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  let A := (finite_support_on_quotient U hK K.isOpen φ.property).toFinset
  have h := sphericalCosetOperator_coeff U hz hK K.isOpen ρ hχ φ v (L.comp P) 1
  rw [map_one, Module.End.one_apply, LinearMap.comp_apply, Compact.averageMap_id _ _ _ _ _ (Y φ v).property,
    sphericalHeckeAction, finsum_eq_sum_of_support_subset _ (s := A) ?_] at h
  · rw [map_sub, sub_eq_zero, h, sphericalCellFactor, sphericalCosetFunction_self U χ hf, mul_smul,
      map_smul, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [one_mul, LinearMap.comp_apply, ← smul_eq_mul, ← map_smul]
    exact congrArg L (cell_term K hK ρ hρ hχ hf v x.out ((Set.Finite.mem_toFinset _).mp hx))
  · intro x hx
    exact (Set.Finite.mem_toFinset _).mpr fun he => hx (by simp [he])

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

local notation "N" => fun t => Nat.card (K ⧸ conjIntersectionSubgroup K t)

include hK in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem sphericalCosetIndex_ne_zero (t : G) : ((N) t : ℂ) ≠ 0 := by
  have := finite_quotient_conjIntersectionSubgroup K hK t
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem cornerDoubleCoset_compression (t : G) (v : M) :
    (cornerAction μ ρ hρ K hK (doubleCoset K hK μ t) v : V) =
      ((N) t : ℂ) • P (ρ t v) := by
  classical
  have := finite_quotient_conjIntersectionSubgroup K hK t
  let := Fintype.ofFinite (K ⧸ conjIntersectionSubgroup K t)
  change integratedAction μ ρ hρ
    ((μ.real (K : Set G) : ℂ)⁻¹ • TestFunction.doubleCosetIndicator K hK t) v = _
  rw [map_smul, LinearMap.smul_apply,
    integratedAction_doubleCosetIndicator_eq_smul_averageMap μ ρ hρ K hK t v.property,
    smul_smul, ← Nat.card_eq_fintype_card]
  exact congrArg (· • P (ρ t v))
    (inv_mul_cancel_left₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK) _)

/-- Every fixed-central-character cell acts by a universal multiple of the
ordinary double coset operator. The two quotients can have different sizes. -/
theorem sphericalCosetOperator_eq_smul_corner {φ : S} {t : G} {a : ℂ}
    (hf : IsSphericalCosetFunction U ζ χ t a φ.val) :
    Y φ = (sphericalCellFactor K hK φ t / ((N) t : ℂ)) •
      cornerAction μ ρ hρ K hK (doubleCoset K hK μ t) := by
  ext1 v
  apply Subtype.ext
  rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower,
    sphericalCosetOperator_compression K hK hz ρ hρ hχ hf,
    cornerDoubleCoset_compression K hK ρ hρ μ, smul_smul,
    div_mul_cancel₀ _ (sphericalCosetIndex_ne_zero K hK t)]

end Langlands.KazhdanPatterson
