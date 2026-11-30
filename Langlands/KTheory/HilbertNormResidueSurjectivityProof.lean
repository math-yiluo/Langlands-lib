import Langlands.KTheory.HilbertNormResidueSurjectivityStatement

/-!
# Proof of Hilbert symbol surjectivity at a uniformizer

`hilbertNormResidueSurjectivity` proves `HilbertNormResidueSurjectivityStatement`:
when the nonarchimedean local field `F` contains a primitive `n`-th root of unity
and `π` has normalized order one, every `n`-th root of unity in `F` is a value
`hilbertNormResidue hζ a π`. The radical splitting field `R` of `Xⁿ - π` has
degree divisible by `n`, so the faithful Kummer character `Gal(R/F) → μₙ(F)` is
bijective, and the symbol is that character composed with the surjective
`arithmeticFiniteArtin F R`.
-/

noncomputable section

namespace Langlands.KTheory

open Langlands.ClassFieldTheory.Local Langlands.ClassFieldTheory.Local.Artin
  Langlands.ClassFieldTheory.Local.KummerNorm

universe u

/-- Surjectivity at any uniformizer follows from the size of its radical
splitting field and the surjectivity of finite Artin reciprocity. -/
theorem hilbertNormResidueSurjectivity : HilbertNormResidueSurjectivityStatement.{u} := by
  intro F _ _ _ _ n _ hζ π hπ
  let R := radicalField F n (π : F)
  let β := rootOfSplitsXPowSubC (NeZero.pos n) (π : F) R
  have hβ : β ^ n = algebraMap F R (π : F) := rootOfSplitsXPowSubC_pow (π : F) R
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hβ
    exact (map_ne_zero (algebraMap F R)).2 π.ne_zero hβ.symm
  let : IsAbelianGalois F R := isAbelianGalois_radicalField hζ π
  let χ := kummerCharacter hζ hβ
  let d := Nat.card (Gal(R / F))
  have hfixed (σ : Gal(R / F)) : σ (β ^ d) = β ^ d := by
    have hratio : σ β = algebraMap F R (χ σ : Fˣ) * β := by
      dsimp only [χ]
      rw [algebraMap_kummerCharacter, div_mul_cancel₀ _ hβ0]
    have hχ : χ σ ^ d = 1 := by
      rw [← map_pow, show σ ^ d = 1 from pow_card_eq_one', map_one]
    have hχF := congrArg (fun z : rootsOfUnity n F => ((z : Fˣ) : F)) hχ
    have hχpow : ((χ σ : Fˣ) : F) ^ d = 1 := hχF
    rw [map_pow, hratio, mul_pow, ← map_pow, hχpow, map_one, one_mul]
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (β ^ d)).mpr hfixed
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact pow_ne_zero d hβ0 hx.symm
  let xU := Units.mk0 x hx0
  have hxpow : xU ^ n = π ^ d := by
    apply Units.ext
    change x ^ n = (π : F) ^ d
    apply (algebraMap F R).injective
    rw [map_pow, map_pow, hx, pow_right_comm, hβ]
  have horder := congrArg (fun z : Fˣ => normalizedUnitOrder F (.ofMul z)) hxpow
  change normalizedUnitOrder F (n • Additive.ofMul xU) =
    normalizedUnitOrder F (d • Additive.ofMul π) at horder
  rw [map_nsmul, map_nsmul, hπ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at horder
  have hdvd : n ∣ d :=
    Int.ofNat_dvd.mp ⟨normalizedUnitOrder F (.ofMul xU), horder.symm⟩
  have hcard : Nat.card (rootsOfUnity n F) = n := by
    obtain ⟨ζ, hprim⟩ := hζ
    exact card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr
      ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mp hprim⟩
  have hχinj : Function.Injective χ := kummerCharacter_injective hζ hβ
  have hle : Nat.card (rootsOfUnity n F) ≤ d := by
    rw [hcard]
    exact Nat.le_of_dvd (show 0 < d from Nat.card_pos) hdvd
  have hχsurj := (hχinj.bijective_of_nat_card_le hle).surjective
  intro ξ
  obtain ⟨σ, hσ⟩ := hχsurj ξ
  obtain ⟨a, ha⟩ := arithmeticFiniteArtin_surjective F R σ
  exact ⟨a, (hilbertNormResidue_eq_kummerCharacter hζ a hβ).trans (ha ▸ hσ)⟩

end Langlands.KTheory
