# Harish-Chandra's `η` on a commutative centralizer with an invariant complement

The module `Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta` collects algebraic
facts about a finite-dimensional algebra `A` over a field `F` that are used to compare
Harish-Chandra's discriminant `η` (`adjointEta`) with the Jacobian of the Lie orbit map.

## Spectrum and units

- `finite_spectrum_of_finiteDimensional`: the spectrum of `x ∈ A` is finite. Every spectral
  value `k` is a root of the minimal polynomial `p` of `x`, because `p(k)` lies in the spectrum
  of `p(x) = 0` (`spectrum.subset_polynomial_aeval`).
- `exists_isUnit_add_algebraMap`: over an infinite field, `x + c` is a unit for some `c ∈ F`.
- `centralizer_add_algebraMap`: `x + c` and `x` have the same centralizer subalgebra.
- `conjugationCentralizer_eq_centralizer`: if `u` is the unit `x + c`, the conjugation
  centralizer of `x` (`conjugationCentralizer`) is the centralizer of `u` in `Aˣ`.

## Roots in a reduced commutative algebra

`finite_setOf_aeval_eq_zero`: in a reduced commutative finite-dimensional `F`-algebra `C`, a
nonzero polynomial over `F` has finitely many roots. `C` is Artinian and reduced, hence the
finite product of the fields `C ⧸ m` over its maximal ideals (`IsArtinianRing.equivPi`), and a
root in `C` is determined by its images, which are roots in these fields.

## The discriminant

- `adjointEta_eq_det_neg_restrict`: let `C` be a commutative subalgebra with
  `finrank F C = ℓ` (the rank `lieAlgebraRank F A`), `V` a complement of `C`, and `y ∈ C` such
  that `ad y` maps `V` into `V`. Then `η(y) = det(−ad y|_V)`. Indeed `ad y` vanishes on `C`, so
  its characteristic polynomial is `t^ℓ · χ_V(t)` (`charpoly_eq_mul_of_isCompl`), whose
  coefficient of `t^ℓ` is `χ_V(0) = det(−ad y|_V)`.
- `finrank_centralizer_eq_lieAlgebraRank`: if `x` is regular (`x ∈ regularSet F A`) and its
  centralizer `C` is complementary to the image `V` of `ad x`, then `finrank F C = ℓ`. Here
  `ad x` is injective on `V` (its kernel is `C`), so `χ_V(0) ≠ 0`, the multiplicity of the root
  `0` of `det(t − ad x) = t^{dim C} χ_V(t)` is `dim C`, and for regular `x` it is `ℓ`
  (`mem_regularSet_iff`).

## Origin

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999: Introduction, printed
p. 2 (PDF p. 17), defines `η(X)` as the coefficient of `t^ℓ` in `det(t − ad X)`, and `|η(H)|`
is the weight of Weyl's integration formula (§1.3, Lemma 1.8, printed p. 8, PDF p. 23). The
description of `η(H)` as a determinant on a complement of the centralizer is not stated on p. 2;
here it is `adjointEta_eq_det_neg_restrict` (compare the notation `η_{g/m}(Y) = det(ad Y)_{g/m}`
on printed p. 8). The proofs here are internal derivations.
