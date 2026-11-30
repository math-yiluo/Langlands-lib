# Proof of the laws of the archimedean Hilbert symbols

The module `Langlands.KTheory.ArchimedeanHilbertSymbolProof` proves the theorem
`Langlands.KTheory.archimedeanHilbertSymbol_laws : ArchimedeanHilbertSymbolLawsStatement`,
the proposition `Langlands.KTheory.ArchimedeanHilbertSymbolLawsStatement` of the module
`Langlands.KTheory.ArchimedeanHilbertSymbolStatement`. It adds no hypothesis. For
`n = 1` or `n = 2` the real pairing `realHilbertSymbol n hn`, and for every positive
`n` the complex pairing `complexHilbertSymbol n`, satisfy:

- the Steinberg law: `s a b = 1` whenever `(a : F) + (b : F) = 1`;
- joint continuity of `fun p ↦ s p.1 p.2` on `Fˣ × Fˣ`, for Mathlib's topology on
  units and the subtype topology on `rootsOfUnity n F`;
- injectivity of `q := pairingOnUnitPowerQuotient n s` and of `q.flip`, the two
  adjoint maps of the induced pairing on `UnitsModPow F n = Fˣ/Fˣⁿ`.

The pairings are defined in `Langlands.KTheory.ArchimedeanHilbertSymbol`, the
induced pairing in `Langlands.KTheory.HilbertPowerQuotient`. The proof uses these
definitions, their lemmas and Mathlib; it does not use any other result of the
Library.

## The proof

The real clause splits on `hn`. The lemmas `realHilbertSymbol_two` and
`realHilbertSymbol_one` rewrite `realHilbertSymbol 2` to
`realQuadraticHilbertSymbol` and `realHilbertSymbol 1` to the constant pairing
`realOrderOneHilbertSymbol`. The real quadratic case uses four private lemmas of the
module.

**Steinberg law (`n = 2`).** By `realQuadraticHilbertSymbol_eq_one_iff`, the symbol
of `a` and `b` is `1` unless both are negative. Two negative reals have a negative
sum (`add_neg`), and `1` is not negative, so a pair with `a + b = 1` has symbol `1`.

**Continuity (`n = 2`).** By `realQuadraticHilbertSymbol_apply` the symbol is the
piecewise function equal to the class of `-1` on the set of pairs `(a, b)` with
`a < 0` and `b < 0`, and to `1` elsewhere. The coordinates `p ↦ (p.1 : ℝ)` and
`p ↦ (p.2 : ℝ)` are continuous on `ℝˣ × ℝˣ` (`Units.continuous_val`). The set is
therefore open, as an intersection of two strict inequalities. A unit is nonzero,
so `a < 0` is the same as `a ≤ 0` for `a : ℝˣ`; the set is thus also the
intersection of two non-strict inequalities, which is closed. A clopen set has
empty frontier (`IsClopen.frontier_eq`), so `Continuous.if` applies to the two
constant branches.

**Trivial left kernel (`n = 2`).** The map `q` is a homomorphism, so it suffices
that a class `x` with `q x = 1` is the identity (`injective_iff_map_eq_one`).
Write `x` as the class of a unit `a`. Evaluating `q x = 1` at the class of `-1`
and using `pairingOnUnitPowerQuotient_mk` gives `realQuadraticHilbertSymbol a (-1) = 1`.
Since `-1 < 0`, `realQuadraticHilbertSymbol_eq_one_iff` excludes `a < 0`, and `a ≠ 0`,
so `a > 0`. Then `a` is the square of the unit `√a` (`Real.sq_sqrt`), so it lies in
the subgroup `unitsPow ℝ 2` of squares and its class is the identity.

**Trivial right kernel (`n = 2`).** The sign condition `a < 0 ∧ b < 0` is symmetric
in `a` and `b`. Checking on classes of units, `q.flip = q`, and the right-kernel
assertion becomes the left-kernel one.

**The constant pairings.** `realOrderOneHilbertSymbol` and `complexHilbertSymbol n`
are the constant pairing `1`, so the Steinberg law holds by definition and the
pairing is continuous as a constant map. The quotient `Fˣ/Fˣⁿ` has one element when
the `n`-th power map of `Fˣ` is surjective (its range is then the whole group,
`QuotientGroup.subsingleton_iff`). Every real unit is its own first power. For a
complex unit `a` and `n > 0`, `IsAlgClosed.exists_pow_nat_eq` (Mathlib's
fundamental theorem of algebra gives the instance `IsAlgClosed ℂ`) supplies `z` with
`z ^ n = a`; `z ≠ 0` because `a ≠ 0` and `n ≠ 0`, so `z` is a unit with `z ^ n = a`.
A map out of a type with one element is injective, which gives the injectivity of
`q` and `q.flip`.

## Relation to the sources

The laws are those of the norm residue symbol of a locally compact field `k` in
Moore, §3. On p. 169 Moore lists property (4)′, `(s, t) = (s, (1 − s)t)` for
`s ≠ 1`, which with `t = 1` and bilinearity (1)′ gives the Steinberg law, and
property (5)′, continuity from `k* × k*` into the roots of unity of `k`. On p. 170 he
defines the integer-valued cocycle `b₀` on `ℝ* × ℝ*`, equal to `1` when both
arguments are negative and `0` otherwise, and notes that its reduction modulo `2` is
the real norm residue symbol; for `k = ℂ` the corresponding group `S₀(A)` is zero.
These are the formulas of `realQuadraticHilbertSymbol` (with `0 ↦ 1`, `1 ↦ -1`) and
of the constant `complexHilbertSymbol n`, and the Steinberg law and continuity are
checked above directly from these formulas. On p. 172, ending the proof of the
archimedean case of Theorem 3.2, Moore uses that every nonzero complex number is a
square and that a function on `ℝ* × ℝ*` invariant under squares depends only on the
signs of its arguments. The nondegeneracy proved here rests on the same facts about
power classes, in the form used in Lean: a real unit pairing trivially with `-1` is
positive and hence a square, and every complex unit is an `n`-th power.

## Source

C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications
Mathématiques de l'IHÉS 35 (1968), 5–70, §3: properties (1)′–(5)′ on p. 169, the
cocycle `b₀` and the complex case on p. 170, the square-class argument in the proof of
Theorem 3.2 on p. 172. These are the page numbers printed at the foot of the pages
(PDF pp. 13–16 of the registered copy). Literature ID `moore-1968-group-extensions`,
SHA-256 `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
