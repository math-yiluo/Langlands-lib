import Langlands.Covering.Dual.FirstTwist
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Quotient of the quadratic first twist by a lifted subgroup -/

namespace Langlands.Covering.Dual.FirstTwistData

attribute [local instance] trivialAction

variable {A : Type*} {L : Type*} [CommGroup A] [AddCommGroup L] [Module ℤ L]
  (D : FirstTwistData A L) (R : Subgroup A)

/-- The homomorphic lift `r ↦ (1, r)` over a subgroup on which the pairing is trivial. -/
def subgroupSection (trivial : ∀ r s : R, D.pairing (r : A) (s : A) = 1) :
    R →* D.Extension where
  toFun r := D.sectionMap r
  map_one' := rfl
  map_mul' r s := by
    change D.sectionMap ((r : A) * (s : A)) = D.sectionMap r * D.sectionMap s
    rw [D.sectionMap_mul, D.c₁_eq_one_of_pairing_eq_one _ _ (trivial r s), map_one, one_mul]

variable (trivial : ∀ r s : R, D.pairing (r : A) (s : A) = 1)

@[simp] theorem subgroupSection_apply (r : R) :
    D.subgroupSection R trivial r = D.sectionMap (r : A) := rfl

@[simp] theorem projection_subgroupSection (r : R) :
    D.projection (D.subgroupSection R trivial r) = (r : A) := rfl

variable (skew : ∀ a b : A, D.pairing b a = (D.pairing a b)⁻¹)

/-- The first-twist extension modulo the image of `r ↦ (1, r)`. -/
def QuotientExtension (_skew : ∀ a b : A, D.pairing b a = (D.pairing a b)⁻¹) :=
  D.Extension ⧸ (D.subgroupSection R trivial).range

instance quotientExtensionCommGroup : CommGroup (D.QuotientExtension R trivial skew) := by
  letI : CommGroup D.Extension := D.extensionCommGroup skew
  unfold QuotientExtension
  infer_instance

/-- The quotient homomorphism from the original extension. -/
def quotientMap : D.Extension →* D.QuotientExtension R trivial skew := by
  letI : CommGroup D.Extension := D.extensionCommGroup skew
  exact QuotientGroup.mk' (D.subgroupSection R trivial).range

@[simp] theorem quotientMap_eq_one_iff (x : D.Extension) :
    D.quotientMap R trivial skew x = 1 ↔ x ∈ (D.subgroupSection R trivial).range := by
  let : CommGroup D.Extension := D.extensionCommGroup skew
  exact QuotientGroup.eq_one_iff x

/-- The character group maps into the quotient extension by the class of `(χ, 1)`. -/
def quotientInclusion : D.Character →* D.QuotientExtension R trivial skew :=
  (D.quotientMap R trivial skew).comp D.inclusion

@[simp] theorem quotientInclusion_apply (χ : D.Character) :
    D.quotientInclusion R trivial skew χ = D.quotientMap R trivial skew (D.inclusion χ) := rfl

/-- The first-twist projection descends to a homomorphism onto `A ⧸ R`. -/
def quotientProjection : D.QuotientExtension R trivial skew →* A ⧸ R := by
  letI : CommGroup D.Extension := D.extensionCommGroup skew
  refine QuotientGroup.map (D.subgroupSection R trivial).range R D.projection ?_
  rintro x ⟨r, rfl⟩
  exact r.property

@[simp] theorem quotientProjection_quotientMap (x : D.Extension) :
    D.quotientProjection R trivial skew (D.quotientMap R trivial skew x) =
      QuotientGroup.mk' R (D.projection x) := rfl

theorem quotientMap_surjective : Function.Surjective (D.quotientMap R trivial skew) :=
  QuotientGroup.mk_surjective

theorem quotientInclusion_injective : Function.Injective (D.quotientInclusion R trivial skew) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine bot_unique ?_
  intro χ hχ
  change D.quotientMap R trivial skew (D.inclusion χ) = 1 at hχ
  obtain ⟨r, hr⟩ := (D.quotientMap_eq_one_iff R trivial skew _).mp hχ
  exact congrArg NormalizedTwoCocycle.Extension.left hr.symm

theorem quotientProjection_surjective : Function.Surjective (D.quotientProjection R trivial skew) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective R q
  exact ⟨D.quotientMap R trivial skew (D.sectionMap a), rfl⟩

theorem quotientProjection_ker_eq_range :
    (D.quotientProjection R trivial skew).ker = (D.quotientInclusion R trivial skew).range := by
  apply le_antisymm
  · intro q hq
    obtain ⟨x, rfl⟩ := D.quotientMap_surjective R trivial skew q
    have hx : D.projection x ∈ R := (QuotientGroup.eq_one_iff _).mp hq
    let r : R := ⟨D.projection x, hx⟩
    have hsection : D.quotientMap R trivial skew (D.subgroupSection R trivial r) = 1 :=
      (D.quotientMap_eq_one_iff R trivial skew _).mpr ⟨r, rfl⟩
    refine ⟨x.left, ?_⟩
    have hproduct : D.inclusion x.left * D.subgroupSection R trivial r = x :=
      NormalizedTwoCocycle.Extension.inl_mul_sectionMap D.cocycle x
    calc
      _ = D.quotientMap R trivial skew (D.inclusion x.left) *
          D.quotientMap R trivial skew (D.subgroupSection R trivial r) := by
            rw [hsection, mul_one, quotientInclusion_apply]
      _ = D.quotientMap R trivial skew x := by rw [← map_mul, hproduct]
  · rintro q ⟨χ, rfl⟩
    change D.quotientProjection R trivial skew (D.quotientInclusion R trivial skew χ) = 1
    rw [D.quotientInclusion_apply, D.quotientProjection_quotientMap, D.projection_inclusion, map_one]

end Langlands.Covering.Dual.FirstTwistData
