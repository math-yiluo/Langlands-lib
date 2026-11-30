import Langlands.KTheory.HilbertNormResidueQuadraticStatement
import Langlands.KTheory.HilbertNormResiduePairing

/-!
# The order-two Hilbert norm-residue symbol is the quadratic Hilbert symbol

`hilbertNormResidue_quadratic` proves `HilbertNormResidueQuadraticStatement`:
for a nonarchimedean local field `F : Type` with `2 ≠ 0`, the arithmetic Hilbert
norm-residue symbol `hilbertNormResidue hζ a b` of order two (Milnor,
*Introduction to Algebraic K-Theory* (1971), Remark 15.10, printed p. 152)
equals, in `F`, the quadratic Hilbert symbol
`Langlands.LocalClassField.hilbertSymbol F a b`.

The private lemma `quadratic_eq_one_iff` shows that the two symbols are trivial
for the same pairs `a, b`. For a square `b` both are trivial: the arithmetic
symbol by bimultiplicativity, because its values are square roots of unity, and
the quadratic symbol because the split form `x ^ 2 - b * y ^ 2` represents every
element. For a nonsquare `b` the arithmetic symbol is computed in
`QuadraticAlgebra F b 0`, on whose Galois group the Kummer character of `ω` is
injective; so it is trivial exactly when `a` is a norm from that algebra, which
is the norm test of `hilbertSymbol F b a = hilbertSymbol F a b`. Since both
values are `1` or `-1` and `1 ≠ -1` in `F`, the values agree.
-/

namespace Langlands.KTheory

open Langlands.ClassFieldTheory.Local.Artin Langlands.LocalClassField QuadraticAlgebra

/-- The order-two arithmetic Hilbert norm-residue symbol is trivial exactly when
the quadratic Hilbert symbol is trivial. -/
private theorem quadratic_eq_one_iff {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (2 : F)]
    (hζ : (primitiveRoots 2 F).Nonempty) (a b : Fˣ) :
    hilbertNormResidue hζ a b = 1 ↔ hilbertSymbol F a b = 1 := by
  rw [hilbertSymbol_comm a b]
  by_cases hb : IsSquare (b : F)
  · obtain ⟨r, hr⟩ := hb
    have hr_ne : r ≠ 0 := by
      rintro rfl
      exact b.ne_zero (hr.trans (zero_mul 0))
    let u := Units.mk0 r hr_ne
    have hbu : b = u ^ 2 := by
      apply Units.ext
      rw [pow_two, Units.val_mul]
      exact hr
    have hvalue : hilbertNormResidue hζ a b = 1 := by
      change hilbertNormResiduePairing hζ a b = 1
      rw [hbu, map_pow]
      exact Subtype.ext (hilbertNormResiduePairing hζ a u).property
    have hsign : hilbertSymbol F b a = 1 :=
      (hilbertSymbol_eq_one_iff b a).mpr
        (exists_sq_sub_mul_sq_of_isSquare b.ne_zero ⟨r, hr⟩ (a : F))
    exact iff_of_true hvalue hsign
  · let : Fact (¬ IsSquare (b : F)) := ⟨hb⟩
    let E := QuadraticAlgebra F (b : F) 0
    let β : E := ω
    have hβ : β ^ 2 = algebraMap F E (b : F) := by
      rw [pow_two, show β * β = _ from omega_mul_omega_eq_add]
      simp [Algebra.algebraMap_eq_smul_one]
    have hconj := isQuadraticInvolution_quadraticAlgebraConj b.ne_zero
    let : IsGalois F E := hconj.isGalois
    let : IsCyclic Gal(E/F) := isCyclic_of_prime_card (p := 2) (by
      rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two])
    let : IsAbelianGalois F E := IsAbelianGalois.of_isCyclic F E
    have hβ_ne : β ≠ 0 := by
      rintro h
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hβ
      exact ((_root_.map_ne_zero (algebraMap F E)).mpr b.ne_zero) hβ.symm
    have hinj : Function.Injective (kummerCharacter hζ hβ) := by
      intro σ τ hστ
      have hratio : σ β / β = τ β / β := by
        rw [← algebraMap_kummerCharacter hζ hβ, ← algebraMap_kummerCharacter hζ hβ, hστ]
      have hroot := (div_left_inj' hβ_ne).mp hratio
      apply AlgEquiv.ext
      intro z
      obtain ⟨x, y, hx⟩ := hconj.exists_eq z
      change z = algebraMap F E x + algebraMap F E y * β at hx
      rw [hx, map_add, map_add, map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
        AlgEquiv.commutes, AlgEquiv.commutes, hroot]
    have hsign := normResidueSign_eq_hilbertSymbol hconj (by simpa only [pow_two] using hβ) a
    rw [hilbertNormResidue_eq_kummerCharacter hζ a hβ, map_eq_one_iff _ hinj,
      arithmeticFiniteArtin_eq_one_iff, ← hsign, normResidueSign_eq_one_iff]
    rfl

/-- For a nonarchimedean local field `F` with `2 ≠ 0` and units `a` and `b`, the
order-two arithmetic Hilbert norm-residue symbol `hilbertNormResidue hζ a b`
equals, in `F`, the quadratic Hilbert symbol `hilbertSymbol F a b`. -/
theorem hilbertNormResidue_quadratic : HilbertNormResidueQuadraticStatement := by
  intro F _ _ _ _ _ hζ a b
  have hiff := quadratic_eq_one_iff hζ a b
  have hsq := (mem_rootsOfUnity' 2 _).mp (hilbertNormResidue hζ a b).property
  rcases sq_eq_one_iff.mp hsq with h | h
  · have hsign := hiff.mp (Subtype.ext (Units.ext h))
    simpa [hsign] using h
  · rcases hilbertSymbol_eq_one_or a b with hsign | hsign
    · have hpos := congrArg (fun z : rootsOfUnity 2 F ↦ ((z : Fˣ) : F)) (hiff.mpr hsign)
      have he : (-1 : F) = 1 := h.symm.trans hpos
      exact (two_ne_zero (α := F) (calc
        (2 : F) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := congrArg (· + 1) he.symm
        _ = 0 := neg_add_cancel 1)).elim
    · simpa [hsign] using h

end Langlands.KTheory
