import Langlands.KTheory.ArchimedeanHilbertSymbolStatement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

/-!
# Proof of the laws of the archimedean Hilbert symbols

This file proves `ArchimedeanHilbertSymbolLawsStatement` as `archimedeanHilbertSymbol_laws`.

Moore, `moore-1968-group-extensions` (SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`), §3: the laws (4)′ and
(5)′ on p. 169, the real negative-pair cocycle and the complex case on p. 170, and the
square classes of `ℝˣ` and `ℂˣ` on p. 172 (page numbers printed at the foot of the pages).

For the real quadratic symbol: two negative reals do not sum to `1` (Steinberg law); the set
of pairs of negative units is clopen in `ℝˣ × ℝˣ`, so the sign formula is continuous; a class
pairing trivially with the class of `-1` has a positive representative, which is a square
(nondegeneracy), and the symbol is symmetric. The real order-one symbol and the complex
symbols are constant, and their power quotients have one element: every real unit is a first
power and every complex unit has an `n`-th root.
-/

namespace Langlands.KTheory

open Langlands.GaloisCohomology (UnitsModPow unitsPow mem_unitsPow)

/-- Steinberg law for the real quadratic symbol: two negative reals do not sum to `1`. -/
private theorem realQuadraticHilbertSymbol_steinberg (a b : ℝˣ)
    (hab : (a : ℝ) + (b : ℝ) = 1) : realQuadraticHilbertSymbol a b = 1 := by
  apply (realQuadraticHilbertSymbol_eq_one_iff a b).mpr
  rintro ⟨ha, hb⟩
  have h := add_neg ha hb
  rw [hab] at h
  exact (not_lt_of_ge zero_le_one) h

/-- The real quadratic symbol is jointly continuous: it is constant on the clopen set of
pairs of negative units and on its complement. -/
private theorem realQuadraticHilbertSymbol_continuous :
    Continuous (fun p : ℝˣ × ℝˣ ↦ realQuadraticHilbertSymbol p.1 p.2) := by
  let x : ℝˣ × ℝˣ → ℝ := fun p ↦ p.1
  let y : ℝˣ × ℝˣ → ℝ := fun p ↦ p.2
  have hx : Continuous x := Units.continuous_val.comp continuous_fst
  have hy : Continuous y := Units.continuous_val.comp continuous_snd
  have hnegative (a : ℝˣ) : (a : ℝ) < 0 ↔ (a : ℝ) ≤ 0 :=
    ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h a.ne_zero⟩
  have hclopen : IsClopen {p | x p < 0 ∧ y p < 0} := by
    refine ⟨?_, (isOpen_lt hx continuous_const).inter (isOpen_lt hy continuous_const)⟩
    convert (isClosed_le hx continuous_const).inter (isClosed_le hy continuous_const) using 1
    ext p
    exact and_congr (hnegative p.1) (hnegative p.2)
  simp_rw [realQuadraticHilbertSymbol_apply]
  refine Continuous.if (p := fun p ↦ x p < 0 ∧ y p < 0) ?_ continuous_const continuous_const
  intro p hp
  rw [hclopen.frontier_eq] at hp
  exact hp.elim

/-- The pairing induced by the real quadratic symbol on `ℝˣ/ℝˣ²` has trivial left kernel:
a class pairing trivially with the class of `-1` has a positive representative, which is
the square of its real square root. -/
private theorem realQuadraticHilbertSymbol_powerQuotient_injective :
    Function.Injective (pairingOnUnitPowerQuotient 2 realQuadraticHilbertSymbol) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (unitsPow ℝ 2) x
  have ht : realQuadraticHilbertSymbol a (-1) = 1 := by
    have h := DFunLike.congr_fun hx (((-1 : ℝˣ) : UnitsModPow ℝ 2))
    change pairingOnUnitPowerQuotient 2 realQuadraticHilbertSymbol
      (a : UnitsModPow ℝ 2) ((-1 : ℝˣ) : UnitsModPow ℝ 2) = 1 at h
    simpa only [pairingOnUnitPowerQuotient_mk] using h
  have hpos : 0 < (a : ℝ) := by
    refine lt_of_le_of_ne (le_of_not_gt ?_) a.ne_zero.symm
    intro hneg
    exact (realQuadraticHilbertSymbol_eq_one_iff a (-1)).mp ht ⟨hneg, by simp⟩
  apply (QuotientGroup.eq_one_iff a).mpr
  exact mem_unitsPow.mpr ⟨Units.mk0 (Real.sqrt (a : ℝ)) (Real.sqrt_pos.mpr hpos).ne',
    Units.ext (Real.sq_sqrt hpos.le)⟩

/-- The pairing induced by the real quadratic symbol on `ℝˣ/ℝˣ²` is symmetric, because the
sign condition defining the symbol is symmetric. -/
private theorem realQuadraticHilbertSymbol_powerQuotient_flip :
    (pairingOnUnitPowerQuotient 2 realQuadraticHilbertSymbol).flip =
      pairingOnUnitPowerQuotient 2 realQuadraticHilbertSymbol := by
  apply MonoidHom.ext
  intro x
  apply MonoidHom.ext
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (unitsPow ℝ 2) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (unitsPow ℝ 2) y
  change (pairingOnUnitPowerQuotient 2 realQuadraticHilbertSymbol).flip
    (a : UnitsModPow ℝ 2) (b : UnitsModPow ℝ 2) =
      pairingOnUnitPowerQuotient 2 realQuadraticHilbertSymbol
        (a : UnitsModPow ℝ 2) (b : UnitsModPow ℝ 2)
  simp [realQuadraticHilbertSymbol_apply, and_comm]

/-- If every unit of `F` is an `n`-th power, then `Fˣ/Fˣⁿ` has one element. -/
private theorem unitsModPow_subsingleton_of_surjective {F : Type*} [Field F] {n : ℕ}
    (h : Function.Surjective (fun a : Fˣ ↦ a ^ n)) : Subsingleton (UnitsModPow F n) :=
  QuotientGroup.subsingleton_iff.mpr (MonoidHom.range_eq_top.mpr h)

/-- The laws of the archimedean Hilbert symbols: for `n = 1` or `2` the real symbol, and for
every positive `n` the complex symbol, satisfies the Steinberg law, is jointly continuous, and
induces a pairing on units modulo `n`-th powers with trivial left and right kernels. -/
theorem archimedeanHilbertSymbol_laws : ArchimedeanHilbertSymbolLawsStatement := by
  constructor
  · intro n hn
    rcases hn with rfl | rfl
    · have : Subsingleton (UnitsModPow ℝ 1) :=
        unitsModPow_subsingleton_of_surjective (fun a ↦ ⟨a, pow_one a⟩)
      dsimp only
      rw [realHilbertSymbol_one]
      exact ⟨fun _ _ _ ↦ rfl, continuous_const,
        Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
    · dsimp only
      rw [realHilbertSymbol_two]
      exact ⟨realQuadraticHilbertSymbol_steinberg, realQuadraticHilbertSymbol_continuous,
        realQuadraticHilbertSymbol_powerQuotient_injective,
        realQuadraticHilbertSymbol_powerQuotient_flip.symm ▸
          realQuadraticHilbertSymbol_powerQuotient_injective⟩
  · intro n hn
    have : Subsingleton (UnitsModPow ℂ n) := unitsModPow_subsingleton_of_surjective <| by
      intro a
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (NeZero.pos n)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact a.ne_zero (hz.symm.trans (zero_pow (NeZero.ne n)))
      exact ⟨Units.mk0 z hz0, Units.ext hz⟩
    exact ⟨fun _ _ _ ↦ rfl, continuous_const,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩

end Langlands.KTheory
