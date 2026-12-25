# Transport of the neighbor tests

`mixedNeighbors` proves `MixedNeighborsStatement`: the two neighbor tests of
AGIKMS Lemma 7.1.3 pass to the tempered base of the mixed label in case (c) of
Lemma 7.2.3 (`StarChain.CaseC`), as used in the proof of Lemma 7.6.2. Besides
the assumed `MixedReplacementStatement`, the proof uses only the derivative
criterion `DerivativeSystem.Criterion` and the upper and lower Jacquet
occurrences `Setting.Inputs.upper` and `Setting.Inputs.lower` for the original
marked summand `T.dual π`. Write `σ'` for the new base and `τ` for the mixed
label.

## The new base

`MixedReplacementStatement` is applied to the replacement `C.mixed`, with unit
dimensions and no restriction on the allowed types. Its hypotheses are the
positivity of the lengths, the self-duality of the classes of `φ₀`, the
multiplicity `m > 1` of case (c) and the chain conditions of `C`. From the
resulting multiset equality the private lemma `support` reads off three facts
about the parameter of `σ'`:

- every block of `σ'` is a block of `φ₀`, since the only blocks that may be
  added are copies of the predecessor `(ρ, d-2)`, which lies in `φ₀` when
  `d > 2`;
- every block of `φ₀` off the line `ρ`, or of length below `d`, is a block of
  `σ'`;
- the top `(ρ, t)` is not a block of `σ'`. Counting `(ρ, t)` on both sides uses
  its multiplicity one when `d < t`, and the multiplicity `m` of the bottom when
  `d = t`.

The third conclusion of `MixedReplacementStatement` shows that the lengths of
the parity of `d` from `d` up to but excluding `t` survive in `σ'`. Off the
line `ρ` or below `d`, the shifted generator values of `σ'` are those of `σ₀`,
so `σ'` and `σ₀` have the same blocks and generator values there. Since `τ`
adds the pair `(b, n)` to `σ'` and restricts to it, while `T.dual π` adds the
same pair to `φ₀` and restricts to `σ₀`, also `τ` and `T.dual π` have the same
blocks and generator values there; at `(b, n)` this is the supplied value
hypothesis.

## The transfer lemma

The private lemma `transfer` moves a nonzero chain of `l` derivatives from the
length `k` on the line `b` between two representations whose parameters have
the same blocks on `b` at lengths at most `k`, with the same generator values
there, provided no intermediate length `k-2i` with `0 < i < l` occurs. Both
chains are then characterized by the same `ChainTest` through
`DerivativeSystem.chain_ne_none_iff`.

## The upper test

Let `k > n` be the upper neighbor of `n` on the line `b` in `σ'`. Suppose
`b = ρ`. Then `k` is a length of `φ₀`, has the parity of `n` and hence of `d`,
and is below `t`: no length above `t` occurs, and `t` itself is missing from
`σ'`. If `n < d`, the predecessor `d-2 ≥ n` lies in `σ'`, so `k ≤ d-2`. If
`n ≥ d`, then `n < k < t` and `n` would survive in `σ'`, against the
minimality of `k`. Hence, on any line, every length at most `k` lies in the
region where the four representations `σ'`, `σ₀`, `τ` and `T.dual π` agree as
above. Comparing minima identifies `k` with the upper neighbor `T.dUp` in `φ₀`.
Then `transfer` moves the given nonzero chain from `σ'` to `σ₀`,
`Setting.Inputs.upper` gives the chain for `T.dual π`, and `transfer` moves it
to `τ`.

## The lower test

Assume that no length at least `n` occurs on the line `b` in `σ'`. Off the
line `ρ` the private lemma `lower` applies: the lower lengths of `σ'` and `φ₀`
agree, so do the lower neighbors, `φ₀` has no upper neighbor either, and
`transfer` moves the chain of `Setting.Inputs.lower` from `T.dual π` to `τ`.
On the line `ρ`, the predecessor (if `n < d`) or the surviving length `n` (if
`d ≤ n < t`) would be a length at least `n`, so `d ≤ n` and `t ≤ n`. Outside
the excluded case `t = d ≤ n` one has `d < t`, the block `(ρ, t-2)` survives,
and the lower neighbor is at least `t-2`. By `DerivativeSystem.chain_add`, the
supplied nonzero chain of `(n-(t-2))/2` steps for `τ` begins with the chain of
`(n-d₋)/2` steps, which is therefore nonzero.

## The odd empty line

If `n` is odd and the line `b` carries no block of `σ'`, then `b ≠ ρ`:
otherwise `d` has the parity of `n`, so `d > 2`, and the predecessor
`(ρ, d-2)` would lie in `σ'`. The supplied value hypothesis then gives the
generator value of `τ` at `(b, n)`.
