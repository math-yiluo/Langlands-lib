import Langlands.Ngo.Local.ImageDual
import Mathlib.Algebra.Category.Grp.Injective

/-! # Computing the dual image by descent and extension of characters -/

universe u v

namespace Langlands.Ngo.Local

open CategoryTheory Multiplicative
open Langlands.GroupScheme.Diagonalizable

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)

private theorem descent_to_range {R : Type v} [CommRing R] (κ : Multiplicative M →* Rˣ) :
    (∀ m ∈ f.ker, κ (ofAdd m) = 1) ↔
      ∃! χ : Multiplicative f.range →* Rˣ, χ.comp f.rangeRestrict.toMultiplicative = κ := by
  constructor
  · intro h
    let g := QuotientAddGroup.lift f.ker (MonoidHom.toAdditiveRight κ)
      (fun m hm => congrArg Additive.ofMul (h m hm))
    let χ := AddMonoidHom.toMultiplicativeLeft
      (g.comp (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom)
    have he (m : M) : χ (ofAdd (f.rangeRestrict m)) = κ (ofAdd m) := by
      have e : (QuotientAddGroup.quotientKerEquivRange f).symm (f.rangeRestrict m) =
          (m : M ⧸ f.ker) := (AddEquiv.symm_apply_eq _).mpr rfl
      change (g ((QuotientAddGroup.quotientKerEquivRange f).symm (f.rangeRestrict m))).toMul = _
      rw [e]
      rfl
    refine ⟨χ, MonoidHom.ext fun m => he m.toAdd, ?_⟩
    intro ψ hψ
    apply MonoidHom.ext
    intro n
    obtain ⟨m, hm⟩ := f.rangeRestrict_surjective n.toAdd
    rw [show n = ofAdd (f.rangeRestrict m) from congrArg ofAdd hm.symm, he]
    exact DFunLike.congr_fun hψ (ofAdd m)
  · rintro ⟨χ, rfl, -⟩ m hm
    have e : f.rangeRestrict m = 0 := Subtype.ext hm
    change χ (ofAdd (f.rangeRestrict m)) = 1
    rw [e, ofAdd_zero, map_one]

private theorem extend_from_range {K : Type v} [Field K] [IsAlgClosed K]
    (χ : Multiplicative f.range →* Kˣ) :
    ∃ ψ : Multiplicative N →* Kˣ, ∀ x : f.range, ψ (ofAdd x.val) = χ (ofAdd x) := by
  let : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : K) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact a.toMul.ne_zero (hz.symm.trans (zero_pow hn))
    exact ⟨Additive.ofMul (Units.mk0 z hz0), Units.ext hz⟩
  let : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    f.range.subtype Subtype.val_injective (MonoidHom.toAdditiveRight χ)
  exact ⟨AddMonoidHom.toMultiplicativeLeft ψ,
    fun x => congrArg Additive.toMul (DFunLike.congr_fun hψ x)⟩

/-- The image in diagonalizable groups, including its ring and geometric points. -/
theorem imageDual : ImageDualStatement.{u,v} := by
  intro M N _ _ f
  refine ⟨?_, fun _ _ κ => descent_to_range f κ, ?_⟩
  · intro A _
    obtain ⟨hp, hs⟩ := flat_and_surjective_restrictMap A f.range.subtype Subtype.val_injective
    exact ⟨restrictMap_comp A f.range.subtype f.rangeRestrict, hp, hs,
      isClosedImmersion_restrictMap A f.rangeRestrict f.rangeRestrict_surjective⟩
  · intro K _ _ κ
    constructor
    · intro h
      obtain ⟨χ, hχ, -⟩ := (descent_to_range f κ).mp h
      obtain ⟨ψ, hψ⟩ := extend_from_range f χ
      refine ⟨ψ, MonoidHom.ext fun m => ?_⟩
      exact (hψ (f.rangeRestrict m.toAdd)).trans (DFunLike.congr_fun hχ m)
    · rintro ⟨χ, rfl⟩ m hm
      change χ (ofAdd (f m)) = 1
      rw [show f m = 0 from hm, ofAdd_zero, map_one]

end Langlands.Ngo.Local
