import Langlands.Group.GL.InversionRoots
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor
import Langlands.Representation.RankinSelberg.SpectralRescaling

/-! # The factors of an adjacent block exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Polynomial

universe uF

/-- The numerator for a single pair, in the multiplicative parameter `z = q⁻ˣ`. -/
def pairNormalizingNumerator (q : ℕ) (P : ℂ[X]) (z : ℂ) : ℂ :=
  P.eval (RankinSelberg.spectralPoint q 1 * z)

/-- The denominator for a single pair, in the multiplicative parameter `z = q⁻ˣ`. -/
def pairNormalizingDenominator (P : ℂ[X]) (e : ℂˣ × ℤ) (z : ℂ) : ℂ :=
  P.eval z * ((e.1 : ℂ) * z ^ e.2)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The normalizing numerator reduces to the shifted polynomial of the exchanged pair. -/
theorem normalizingNumerator_adjacentSwap {m : ℕ} {i j : Fin m}
    (hij : i.val + 1 = j.val) (L : Fin m → Fin m → ℂ[X]) (s : Fin m → ℂ) :
    normalizingNumerator T (Equiv.swap i j) L s =
      pairNormalizingNumerator T.residueCardinality (L i j)
        (RankinSelberg.spectralPoint T.residueCardinality (s i - s j)) := by
  have hs : 1 + s i - s j = (s i - s j) + 1 := by ring
  simp only [normalizingNumerator, permutationInversions_adjacentSwap hij, Finset.prod_singleton,
    pairNormalizingNumerator, hs, RankinSelberg.spectralPoint_add T.residueCardinality_gt_one]

/-- The normalizing denominator reduces to the polynomial and epsilon factor of the
exchanged pair. -/
theorem normalizingDenominator_adjacentSwap {m : ℕ} {i j : Fin m}
    (hij : i.val + 1 = j.val) (L : Fin m → Fin m → ℂ[X])
    (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) :
    normalizingDenominator T (Equiv.swap i j) L e s =
      pairNormalizingDenominator (L i j) (e i j)
        (RankinSelberg.spectralPoint T.residueCardinality (s i - s j)) := by
  rw [normalizingDenominator, permutationInversions_adjacentSwap hij, Finset.prod_singleton]
  rfl

end Langlands.NormalizedIntertwining
