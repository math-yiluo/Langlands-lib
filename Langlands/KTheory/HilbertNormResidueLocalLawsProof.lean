import Langlands.KTheory.HilbertNormResidueLocalLawsStatement
import Langlands.KTheory.HilbertNormResidueMilnorK2
import Langlands.KTheory.MilnorK2Laws
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-!
# Proof of continuity and nondegeneracy of the arithmetic Hilbert symbol

`hilbertNormResidue_localLaws` proves `HilbertNormResidueLocalLawsStatement`: for a
nonarchimedean local field `F` with a primitive `n`-th root of unity, the arithmetic Hilbert
pairing `hilbertNormResiduePairing` is jointly continuous on `Fˣ × Fˣ`, and the pairing
`pairingOnUnitPowerQuotient` it induces on `Fˣ/Fˣⁿ` has trivial left and right kernels.

* Skew symmetry `(a, b)ₙ (b, a)ₙ = 1` is `SteinbergSymbol.mul_swap` applied to
  `hilbertNormResidueSteinbergSymbol`.
* Right kernel: if `(a, b)ₙ = 1` for all `a`, then by `hilbertNormResidue_eq_kummerCharacter`,
  the injectivity of the Kummer character and the surjectivity of the finite arithmetic Artin
  map, every automorphism of the radical field of `Xⁿ - b` fixes an `n`-th root `β` of `b`,
  so `β ∈ F` and `b ∈ Fˣⁿ`. The left kernel follows by skew symmetry.
* Continuity: `Fˣⁿ` is open in `Fˣ` (`GaloisCohomology.Local.isOpen_range_powMonoidHom`), so
  `Fˣ/Fˣⁿ` is discrete and the symbol factors through the quotient maps.

Sources: Milnor, *Introduction to Algebraic K-Theory* (1971), §11, printed pp. 94–95 (skew
symmetry of Steinberg symbols), and Remark 15.10, printed p. 152 (the Kummer description of
the symbol); Neukirch, *Algebraic Number Theory* (1999), Chapter V, (3.1) and (3.2)(iv),(vi),
printed pp. 333–334.
-/

namespace Langlands.KTheory

open Polynomial Langlands.ClassFieldTheory.Local.Artin
  Langlands.ClassFieldTheory.Local.KummerNorm
open Langlands.GaloisCohomology (UnitsModPow unitsPow mem_unitsPow)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- Interchanging the two arguments inverts the arithmetic Hilbert symbol. -/
theorem hilbertNormResidue_mul_swap (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    hilbertNormResidue hζ a b * hilbertNormResidue hζ b a = 1 :=
  (hilbertNormResidueSteinbergSymbol hζ).mul_swap a b

/-- An element `b` with `(a, b)ₙ = 1` for every `a` is an `n`-th power. -/
private theorem mem_unitsPow_of_hilbertNormResidue_eq_one_right
    (hζ : (primitiveRoots n F).Nonempty) (b : Fˣ)
    (h : ∀ a : Fˣ, hilbertNormResidue hζ a b = 1) : b ∈ unitsPow F n := by
  let R := radicalField F n (b : F)
  let : IsAbelianGalois F R := isAbelianGalois_radicalField hζ b
  let β := rootOfSplitsXPowSubC (NeZero.pos n) (b : F) R
  have hβ : β ^ n = algebraMap F R (b : F) := rootOfSplitsXPowSubC_pow (b : F) R
  have hfixed (σ : Gal(R/F)) : σ β = β := by
    obtain ⟨a, rfl⟩ := arithmeticFiniteArtin_surjective F R σ
    have hvalue := h a
    rw [hilbertNormResidue_eq_kummerCharacter hζ a hβ] at hvalue
    have hArtin := (map_eq_one_iff _ (kummerCharacter_injective hζ hβ)).mp hvalue
    rw [hArtin, AlgEquiv.one_apply]
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed β).mpr hfixed
  have hpow : c ^ n = (b : F) :=
    (algebraMap F R).injective (by rw [map_pow, hc, hβ])
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact b.ne_zero (hpow.symm.trans (zero_pow (NeZero.ne n)))
  exact mem_unitsPow.mpr ⟨Units.mk0 c hc_ne, Units.ext hpow⟩

/-- The arithmetic Hilbert symbol is jointly continuous on `Fˣ × Fˣ`. -/
private theorem hilbertNormResidue_continuous (hζ : (primitiveRoots n F).Nonempty) :
    Continuous (fun p : Fˣ × Fˣ ↦ hilbertNormResidue hζ p.1 p.2) := by
  obtain ⟨ζ, hprim⟩ := hζ
  have hn : NeZero (n : F) := ((mem_primitiveRoots (NeZero.pos n)).mp hprim).neZero'
  have hopen : IsOpen (unitsPow F n : Set Fˣ) :=
    GaloisCohomology.Local.isOpen_range_powMonoidHom hn.out
  let : DiscreteTopology (UnitsModPow F n) := QuotientGroup.discreteTopology hopen
  let q := pairingOnUnitPowerQuotient n (hilbertNormResiduePairing ⟨ζ, hprim⟩)
  have hq : Continuous (fun p : UnitsModPow F n × UnitsModPow F n ↦ q p.1 p.2) :=
    continuous_of_discreteTopology
  have hmk : Continuous (fun a : Fˣ ↦ (a : UnitsModPow F n)) := QuotientGroup.continuous_mk
  exact hq.comp (hmk.prodMap hmk)

/-- Continuity of the arithmetic Hilbert symbol and nondegeneracy of the pairing it induces
on `Fˣ/Fˣⁿ`, in both arguments. -/
theorem hilbertNormResidue_localLaws : HilbertNormResidueLocalLawsStatement.{u} := by
  intro F _ _ _ _ n _ hζ
  refine ⟨hilbertNormResidue_continuous hζ, ?_, ?_⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (unitsPow F n) x
    apply (QuotientGroup.eq_one_iff a).mpr
    apply mem_unitsPow_of_hilbertNormResidue_eq_one_right hζ
    intro b
    have hab : hilbertNormResidue hζ a b = 1 :=
      DFunLike.congr_fun hx (b : UnitsModPow F n)
    simpa only [hab, one_mul] using hilbertNormResidue_mul_swap hζ a b
  · apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (unitsPow F n) y
    apply (QuotientGroup.eq_one_iff b).mpr
    apply mem_unitsPow_of_hilbertNormResidue_eq_one_right hζ
    intro a
    exact DFunLike.congr_fun hy (a : UnitsModPow F n)

end Langlands.KTheory
