# The restricted form of complex-place compatibility of cyclic weak base change

The module `Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityRestricted`
proves one theorem,

```lean
theorem CyclicBaseChangeComplexPlaceCompatibilityStatement.restricted
    (h : CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}
```

The general statement ([page](CyclicBaseChangeComplexPlaceCompatibilityStatement.md)) concerns a
CM field `F`, a cyclic Galois extension `E/F` of any degree, a cuspidal realization `S` over `F`
with unitary central character and unitary isobaric data `D` over `E` that are a weak base
change of the singleton of `S`. The restricted statement
([page](RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.md)) has the same
conclusion and adds hypotheses: `[E : F]` prime, a finite place `v₀` of `F` with
`v₀ ≠ Harris.conjPlace F v₀`, places `w₀` and `wc` of `E` that are the only places above `v₀`
and above `Harris.conjPlace F v₀`, and supercuspidal components of the class of `S` at `v₀` and
at `Harris.conjPlace F v₀` (in the downstairs spectral universe `uV`). It is therefore the
prime-degree form with two conjugate supercuspidal places.

## Proof

Introduce the data of the restricted statement, discard the primality, the finite places, the
inequality, the two uniqueness hypotheses and the two supercuspidal hypotheses, and apply `h`
to the fields, `r`, `S`, `D`, the unitary central character, the unitarity of `D` and the weak
base change hypothesis. The universe parameters `uF`, `uE`, `uV`, `uW` agree on both sides.

Applied to `cyclicBaseChangeComplexPlaceCompatibility` (module
`Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityProof`), the theorem
proves the restricted statement; the Library also proves it directly as
`restrictedCyclicBaseChangeComplexPlaceCompatibility` (module
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityProof`).
