# Cuspidal weak-induction globalization of discrete-series `κ`-lifts

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationProof`
proves `CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`, the global
realization that Henniart–Herb use in §8.14, by the theorem
`cyclicInductionDiscreteSeriesWeakInductionGlobalization` at the universes `u` of the base field
`F`, `v` of the extension field `E`, `uV` of the space of the `κ`-lift `π` and `uW` of the space
of the discrete series `τ`.

## Statement

Let `E/F` be a cyclic extension of degree `d` of nonarchimedean local fields of characteristic
zero, realized at a finite place `p` of a cyclic extension of number fields `L/K` with exactly one
place `q` of `L` above `p`. Assume the given generators correspond, the extension splits at
infinity and there are split and inert places of arbitrarily large norm outside any finite set.
The extension at `p` may be ramified. Let `τ` be an irreducible square-integrable representation of
`GL_{r+1}(E)` and `π` an irreducible admissible `κ`-lift of `τ` to `GL_{(r+1)d}(F)`. Then there
are cuspidal presentations `S` over `K` and `T` over `L`, with irreducible admissible local
components, such that the class of `S` is a weak induction of the class of `T`, the component of
`S` at `p` is equivalent to `π` and the component of `T` at `q` is equivalent to `τ` through
the given field isomorphisms. The precise hypotheses are those of the statement's module.

## Proof

Apply `cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma` to
`cyclicInductionFundamentalLemma.{0, 0}`. The two field universes here are those of the
completions of number fields used for unramified matching. This gives the fibre trace identity
at `u, v, uW` without imposing unramifiedness on `E/F`.

Now apply `cyclicInductionDiscreteSeriesWeakInductionGlobalization_of_fibreTraceIdentity`
to this identity. As detailed in `CyclicInductionDiscreteSeriesWeakInductionGlobalizationReduction`,
the upper representations in the fibre are Galois conjugates and have equal local traces on
invariant tests. Uniqueness of weak induction leaves at most one lower class, and nonvanishing
forces one to occur. Rescaling the trace identity gives a κ-lift at `p`. Uniqueness of κ-lifts
(§3.11) identifies this local representation with the specified `π` while the upper presentation
realizes `τ` at `q`.

## Source

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §8.14 (printed p. 180).
