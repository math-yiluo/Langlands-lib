# The per-map Whittaker intertwiner premise at a complex place

Module `Langlands.Global.RankinSelberg.ComplexPlaceWhittakerIntertwinerProof`, namespace
`Langlands.Global.RankinSelbergGlobal`. The theorem `complexPlaceWhittakerIntertwiner` proves
the Library statement `ComplexPlaceWhittakerIntertwinerStatement.{u}` (module
`ComplexPlaceWhittakerBridge`) at its universe parameter `u`, with no hypotheses. The statement
is one of the premises of the reduction of `ComplexPlaceFunctionalEquationStatement` (Jacquet
2009, Theorem 2.1, at a complex place). Provenance: internal.
[Statement and reduction](ComplexPlaceWhittakerBridge.md)

## The statement

Let `F` be a number field with compact adele quotient, `ψ` a unitary character of `𝔸_F` trivial
on `F` whose component at the complex place `w` is `ψ_a` (`IsComplexAdditiveComponent ψ w a`),
`T` an actual cuspidal realization of `GL_(r+1)` over `F`, `A` a `(𝔤, K)`-map at `w` from the
`U(r+1)`-finite standard module of a list `d` of complex characters into `T`
(`IsComplexPlaceMap`), and `b` a finite adelic point. Then the map
`f ↦ (g ↦ cuspWhittaker F T ψ.complex (A f) (ι_w(g) b))` is a `ℂ`-linear map `B` with
`IsComplexWhittakerIntertwiner r d a B`, and the same map for `ψ.complex⁻¹` is one with
`IsComplexWhittakerIntertwiner r d (-a) B`. Here `ι_w(g) b` is
`complexPlacePoint F (r + 1) w g * finitePoint F (r + 1) b`.

## The proof

The proof is the single term

```lean
complexPlaceWhittakerIntertwinerReduction.{u} complexPlaceWhittakerAnalytic.{u}
```

It combines two Library theorems.

* `complexPlaceWhittakerIntertwinerReduction` (module `ComplexPlaceWhittakerBridge`) proves
  `ComplexPlaceWhittakerIntertwinerReductionStatement`, the implication
  `ComplexPlaceWhittakerAnalyticStatement → ComplexPlaceWhittakerIntertwinerStatement`. For a
  standard additive character `χ` whose component at `w` is `ψ_c`, it builds `B` from the
  linearity of `cuspWhittaker` in the vector (`UnramifiedWhittaker.cuspWhittaker_add`,
  `cuspWhittaker_smul`) and checks the five clauses of `IsComplexWhittakerIntertwiner`:
  `θ`-equivariance by `complexPlaceRestriction_mul_left`, `U(r+1)`-equivariance by
  `complexPlaceRestriction_rightTranslation` (both in `ComplexPlaceWhittakerEquivariance`), and
  smoothness, polynomial growth and Lie compatibility by the analytic premise applied to the
  vector `A f`. It uses this for `χ = ψ.complex` with `c = a` (`complexComponent_complex`) and
  for `χ = ψ.complex⁻¹` with `c = -a` (`complexComponent_complex_inv`); both characters are
  standard by `isStandardAdditiveCharacter_of_unitary` and
  `Unfolding.isStandardAdditiveCharacter_inv`.
  [Bridge module](ComplexPlaceWhittakerBridge.md)
* `complexPlaceWhittakerAnalytic` (module `ComplexPlaceWhittakerAnalyticProof`) proves
  `ComplexPlaceWhittakerAnalyticStatement` with no hypotheses: for a standard additive
  character `χ` and a vector `x` of `T`, the function `g ↦ W_x(ι_w(g) b)` is smooth on
  `GL_(r+1)(ℂ)`, is bounded by `C ‖g‖_H^N` for Jacquet's height `complexMatrixHeight`, and the
  Lie action at `w` of a real direction `X` on `x` gives its right derivative along `X`.
  [Analytic premise](ComplexPlaceWhittakerAnalyticProof.md)

Both theorems are used at the same universe `u`, so the proof holds at every universe level
of the statement. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Jacquet, *Archimedean Rankin–Selberg integrals* (2009): Theorem 2.1, the height (2.1) and
moderate growth (p. 3). The reduction and the analytic argument are internal to the Library.
