# Class comparisons for the unweighted Lie identity

The [unweighted diagram](UnweightedTransfer.md) uses sums of orbital integrals
multiplied class by class by the square root of the absolute discriminant.
[Ngô 1.11.1](../../Ngo/Ordinary.md) uses orbital integrals without these
multipliers and has a power of the residue cardinality on the right. This
module proves the conversion once the individual classes have been identified.

## Comparing one family

Let `S : LieSumData F` with quotient measures `m` and weights `w` be one
side of a diagram. Write `I(c)` for the orbital integral of `unitTest S.U`
using `m.ν c` at `S.point c`, and `D(c)` for its Lie discriminant.
`S.MatchesClasses m w z a b` asks for a bijection `e` from the classes of
`S` to the index set of `a` and `b` with

* `w(c) = a(e(c))`,
* `|D(c)|^{1/2} I(c) = z b(e(c))`.

Here `a` is the coefficient and `b` the orbital integral in the second
system, in the normalization chosen for that system. Reindexing the finite
sum by `e` and factoring out `z` gives
`S.unweightedValue m w = z ∑ᵢ a(i) b(i)` (`MatchesClasses.value_eq`).

For comparison with unnormalized integrals, `MatchesUnits` asks for a
bijection with the same weights, `|D(c)| = (qⁿ)⁻¹` and
`I(c) = z b(e(c))` separately. The theorem `MatchesUnits.normalized` gives
`MatchesClasses` with multiplier `discScale q n * z`, where `discScale q n`
is the complex image of the nonnegative square root of `(qⁿ)⁻¹`.

## Both sides of an ordinary pair

`Ngo.OrdinaryPair.MatchesSums` takes an [ordinary pair](../../Ngo/Ordinary.md)
`P` and the ambient and endoscopic class systems `S` and `T` with their
measures, together with ambient weights `w`. In particular `P` supplies an
integral endoscopic section with regular semisimple ambient generic image,
two Kostant orbits and their centralizer tori. The comparison asks for

* Haar measures `dt, du` matched by `P.Matching` and a character `χ` with
  `P.HasCharacter χ`, which uses a transferred cameral lift,
* a frame over the geometric disc and a complementary half with nonzero
  resultant, of order `r`,
* a natural number `n` and a common positive real multiplier `z` for the
  quotient measures at the level of the individual unit integrals.

For `q = Nat.card P.k`, the required class comparisons are the following.

* `MatchesKappaClasses` uses `MatchesUnits` with exponent `n + 2r` and
  compares `w` with `lieOrbitWeight P.s χ` on the invariant of the
  transporter from the ambient base point. The individual integrals are
  `classIntegral` for `P.s.family dt` and the Lie lattice test of `P.s`.
* `MatchesStableClasses` uses exponent `n` and compares with the classes of
  `P.t.family du` for the Lie lattice test of `P.t`, with all coefficients
  equal to one.

The respective `value_eq` lemmas apply the one-family calculation. By the
definitions of [the κ-integral](../../Ngo/KappaLieIntegral.md) and the
[stable integral](../../Ngo/Nonstandard/LiePicard.md), the two sums after
removing `discScale` and `z` are `kappaLieIntegral P.s dt χ` and
`P.t.orbital du`. The stable calculation simplifies each coefficient one.

`MatchesSums.unweighted` applies `P.Comparison` at these same choices. Its
factor `q^r` cancels because
`discScale q (n + 2r) * q^r = discScale q n` for `q > 0`. The proof of
`discScale_add_twice` splits the power as `qⁿ (qʳ)²`, distributes the
square root, and uses positivity of `q` to cancel the inverse. The two
unweighted values are therefore equal. The argument does not require
either orbital sum to be nonzero.

The comparison predicates relate the specified values at individual
classes. They do not construct the geometric pair, prove the discriminant
valuations or supply a transport of quotient measures. Those inputs must
be justified in each application.
