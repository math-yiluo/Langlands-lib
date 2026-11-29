# The degree congruence lattice of a split pinning

For a split pinning `p`, let \(Y\) be `cocharacterLattice p.torus` and let
\(Q\) be a Mathlib `QuadraticForm ℤ Y`. The submodule
`cocharacterCongruenceLattice p Q n` consists of the \(y\in Y\) satisfying

\[
  n\mid B_Q(y,z)\quad\text{for every }z\in Y,\qquad
  B_Q(y,z)=Q(y+z)-Q(y)-Q(z).
\]

`mem_cocharacterCongruenceLattice` gives this test using `Q.polarBilin`.
`cocharacterCongruenceInclusion` is the subtype inclusion into the actual
cocharacter lattice, and `cocharacterCongruenceInclusion_injective` proves
its injectivity. This realizes the integral lattice used in the split torus
isogeny and the modified root datum.

The split-torus coordinate results give finite generation and torsion-freeness
of \(Y\), so it is free over \(\mathbb Z\). The general congruence construction
with `Q.polarBilin` then gives the finite and free module instances. At positive
degree `cocharacterCongruenceLattice_finrank` identifies the two integral ranks
and `cocharacterCongruenceLattice_finiteQuotient` gives the finite quotient. The
rank argument uses the image of multiplication by \(n\) and applies to degenerate
polarizations and tori of rank zero.

Given preservation of \(B_Q\), each operator in Mathlib's
`weylGroupCorootRep` is a linear equivalence and therefore preserves congruence
membership. `cocharacterCongruenceWeylRep` forms the subrepresentation of this
cocharacter representation, using Mathlib's opposite Weyl subgroup convention.
`cocharacterCongruenceInclusion_weylRep` states that inclusion commutes with
each action operator. For a `WeylInvariantQuadraticForm`, `congruenceWeylRep`
uses `IsWeylInvariant.polarization_invariant` to supply preservation of \(B_Q\).

## Sources

- Gan and Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  §3.4, p. 206, and §5.1, pp. 212–213 (PDF pp. 224 and 230–231). The congruence
  and the inclusion \(nY\subseteq Y_{Q,n}\) give the lattice for the torus isogeny
  and the modified datum. Literature ID `gan-gao-2018-langlands-weissman-program`,
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Weissman, *Split metaplectic groups and their L-groups*, §1.3, Definition 1.1,
  Lemma 1.2 and Construction 1.3, pp. 94–95 (PDF pp. 6–7). The polarization and
  its Weyl invariance give the membership test and the invariant submodule.
  Literature ID `weissman-2014-split-metaplectic-groups`, SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`.
