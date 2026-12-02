# An unlinked complex parameter is determined by its two exponent multisets (statement)

Module `Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryStatement`,
namespace `Langlands.Archimedean`. It contains one proposition definition and no proof:
`ComplexUnlinkedParameterRecoveryStatement`.

In words: write a character of `ℂ^×` as `z ↦ z^x z̄^y`, with `x − y` an integer. A finite list
of such characters in which no two are linked, in the sense of Tadić, is determined up to
order by the multiset of the `x` and the multiset of the `y`.

## Setting and notation from the Library

- `ComplexCharacterData` (module `Langlands.LocalFactor.ArchimedeanAttachment`) records a
  continuous character `χ` of `ℂ^×` with a weight `l : ℤ` and an exponent `t : ℂ` such that
  `χ(z) = (z/|z|)^l |z|^{2t}`. The character is determined by `l` and `t`.
- `zExponent d = t + l/2` and `zBarExponent d = t − l/2` (module
  `Langlands.Automorphic.ComplexPlaceParameterWeights`): with `x = t + l/2` and `y = t − l/2`
  the character is `z ↦ z^x z̄^y`, where `z^x z̄^y` means `(z/|z|)^{x−y} |z|^{x+y}`. The pair
  `(x, y)` determines `(l, t)` and conversely; `x − y = l` is an integer.
- `IsComplexLinked d e` and `IsComplexUnlinked ds` (module
  `Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleSplit`): `d` and `e`
  are linked when `x_d − x_e = p` and `y_d − y_e = q` for integers `p`, `q` with `p q > 0`;
  `ds` is unlinked when no two of its members (at different positions) are linked. This is
  Tadić's condition for the irreducibility of the principal series of `GL_n(ℂ)` (Tadić 2009,
  §3, p. 11, and Lemmas 3.2–3.3, pp. 12–13).

## Statement

`ComplexUnlinkedParameterRecoveryStatement`: for all lists `ds`, `ds'` of
`ComplexCharacterData`, if

- `IsComplexUnlinked ds` and `IsComplexUnlinked ds'`,
- `ds.map zExponent` is a permutation of `ds'.map zExponent`,
- `ds.map zBarExponent` is a permutation of `ds'.map zBarExponent`,

then `ds` is a permutation of `ds'`.

The two permutation hypotheses are independent: they say that the multisets `{x_i}` and
`{y_i}` agree, not that the multisets of pairs `(x_i, y_i)` agree. Without the unlinkedness
the conclusion fails: the lists `[(1, 1), (0, 0)]` and `[(1, 0), (0, 1)]` (pairs `(x, y)`)
have the same two multisets; the first list is linked (`p = q = 1`), the second is not.

## Why the statement is true

1. *Classes modulo the integers.* Since `x − y` is an integer for every character,
   `x_i − x_j` is an integer exactly when `y_i − y_j` is. Split each list according to the
   class of `x` in `ℂ/ℤ`; the class of `y` is the same. The hypotheses restrict to each class:
   the `x` and the `y` of the class `c` in `ds` are the members of the two multisets lying in
   `c + ℤ`, and the same for `ds'`. Within a class the differences of the `x` are integers, so
   the `x` are totally ordered by their real parts, and so are the `y`.
2. *Unlinked means order-reversing.* Within one class, two characters `i ≠ j` are linked
   exactly when `(x_i − x_j)(y_i − y_j) > 0`. So in an unlinked list, `x_i < x_j` implies
   `y_i ≥ y_j` (comparing real parts within the class).
3. *The order-reversing pairing is unique.* Let `X` and `Y` be the multisets of `x` and `y`
   in one class, of the same size, and `x_min`, `y_max` the least member of `X` and the
   greatest member of `Y` (by real parts; within a class this determines the value). An
   unlinked list with these multisets contains the character `(x_min, y_max)`. Otherwise
   take a character `(x_min, y')` and a character `(x', y_max)` of the list: then
   `y' ≠ y_max` and `x' ≠ x_min`, so `x_min − x'` and `y' − y_max` are negative integers and
   the two characters are linked. Remove `(x_min, y_max)` from both lists; what remains is
   unlinked, with the multisets `X − {x_min}` and `Y − {y_max}`, and the induction on the
   size continues. Hence the multiset of the pairs `(x_i, y_i)` in the class is determined by
   `X` and `Y`.
4. A character is determined by its pair `(x, y)`, so the multisets of characters of `ds` and
   `ds'` agree class by class, and `ds` is a permutation of `ds'`.

The argument is elementary; it uses neither representation theory nor the irreducibility
criterion, only the definition of linked characters.

## Provenance

Derived content, formulated for this Library. The notion of linked characters is Tadić's:
M. Tadić, *`GL(n, ℂ)^` and `GL(n, ℝ)^`*, in Automorphic Forms and L-functions II. Local
Aspects, Contemporary Mathematics 489, AMS, 2009, pp. 285–313, §3, p. 11 (in the author's
PDF, whose running-head page numbers are used here), where `δ₁ × δ₂` is reducible exactly when
`δ₁ δ₂^{−1} = z^p z̄^q` with integers `p q > 0`; with Lemmas 3.2–3.3 (pp. 12–13) the principal
series `δ₁ × ⋯ × δ_n` is irreducible exactly when no two `δ_i` are linked. The recovery of the
pairing from the two multisets for unlinked lists is the combinatorial step above.

## Use

At a complex place, gamma factors of twists by unitary characters of large weight determine
the multisets `{x_i}` and `{y_i}` of a parameter and nothing more
(`Langlands.LocalFactor.Archimedean.ComplexWeightTwistIsolationStatement`). Parameters of
unitary isobaric data are unlinked
(`Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement`), and this statement then
recovers the parameter. The three statements are premises of
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`.
