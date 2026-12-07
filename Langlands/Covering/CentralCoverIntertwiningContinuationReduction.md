# Reduction of intertwining continuation on a finite central covering

`Langlands.Covering.CentralCoverIntertwiningContinuationReduction` gives two sufficient
conditions for `CoverIntertwiningMeromorphicContinuationStatement`. Both conditions use its
number field, parabolic, Weyl conjugation, and automorphic data. In particular,
`π : E → G(𝔸)` is the covering homomorphism, `σ` lifts `G(F)`, and `jU` and `jV` lift the
adelic unipotent radicals. The integral is `intertwiningOperator` from
`Langlands.Covering.CentralCoverEisensteinSeries`.

## Finite span

`CoverIntertwiningFiniteSpanStatement` asks for a finite family `ψ i` of automorphic
functions on `jV(V(𝔸)) σ(M'(F)) \ E` and a real threshold `R₁`. For every `R₁`-regular
parameter `λ`, the intertwining integral `M(w, λ)φ` must lie in the complex span of these
functions in `E → ℂ`. Here regularity is the inequality `r.IsRegularParameter hA hT R₁ λ`
used in the target statement. This is the covering form of the finiteness lemma of
Bernstein–Lapid §8.2.

## Meromorphic continuation in the product topology

`CoverIntertwiningWeakMeromorphicContinuationStatement` asks for a family `H` with values in
`E → ℂ`, a domain of holomorphy `D`, and a threshold `R₂`. The family must satisfy
`IsMeromorphicInCoordinatesOn H D` with the product topology on `E → ℂ`, and `H λ` must
agree with the intertwining integral at every `R₂`-regular parameter. The meromorphy
condition is for the function-valued family and uses local scalar denominators shared by
all evaluations on `E`. This is the product-topology form of the continuation obtained
in Bernstein–Lapid §8.5, with the cover as the domain of the automorphic functions.

## Proof of the reduction

`coverIntertwiningMeromorphicContinuationReduction` proves
`CoverIntertwiningMeromorphicContinuationReductionStatement`. It restricts the two
hypotheses to the regular region with threshold `max R₁ R₂`. There `H λ` lies in the span
of the `ψ i` by agreement with the integral. The lemma
`exists_meromorphic_expansion_of_mem_span` selects a linearly independent subfamily and
obtains its coefficients by continuous linear maps from the product space given by
finitely many evaluations on `E`. The coefficients have the common domain `D`. Replacing
`H λ` by the integral gives the required finite expansion on the regular region. The
proof is the same finite-dimensional argument as in
`Langlands.Global.AdelicIntertwiningContinuationReduction`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), pp. 187–234. Theorem 2.3 (3), p. 191, gives finite-dimensional
  meromorphic continuation. The finiteness lemma in §8.2, p. 222, and the continuation
  argument of §8.5, pp. 224–225, give the two inputs in the linear setting. Section 3.1,
  p. 192, gives the locally convex notion of meromorphy.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  I.1.1 and I.1.3, for the finite central coverings and their splittings.
