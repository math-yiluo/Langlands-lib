# The dual group of a Brylinski–Deligne cover and the characters of its centre

Let `p : SplitPinning G` be a split pinning of an affine group scheme `G` over a
field \(F\), with cocharacter lattice \(Y\), let `Q : WeylInvariantQuadraticForm p`
be a Weyl-invariant quadratic form on \(Y\) and let \(n\) be a positive integer
(`[NeZero n]`). Write \(Y_{Q,n}\) for the congruence lattice
`congruenceLattice (polarization Q.form) n` and \(Y^{sc}_{Q,n}\subseteq Y_{Q,n}\) for
`modifiedCorootLattice Q n`, the span of the modified coroots
\(n_\alpha\alpha^\vee\) with \(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\).

This module specializes the Library's pinned dual group of the modified root datum
(`Langlands.Covering.Dual.ModifiedDualGroup`) and its centre model
(`Langlands.Covering.Dual.ModifiedDualCentre`) to the root datum `p.rootDatum`, the
form `Q.form` and the base `p.base` of a pinning, and turns the centre model into a
homomorphism from the character group
\(\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\) (`LatticeQuotientCharacter Q n`)
into the centre of the group of complex points of the dual group. This is the map along
which Gan–Gao §5.2 push out the fundamental extension
(`Langlands.Covering.BrylinskiDeligne.FundamentalExtension`).

The two local instances of the file supply what the dual-group construction needs of a
pinning: the root datum of a split pinning is reduced (the `isReduced` field of
`SplitPinning`), and the cocharacter lattice of its split maximal torus is finitely
generated (`IsSplitTorus.finite_cocharacterLattice`). As in the dual-group construction,
\(F\) and the field \(k\) of definition of the dual group lie in one universe.

## The dual group and its centre over a field `k`

- `dualGroup Q n k` is `Dual.modifiedDualGroup p.rootDatum Q.form n _ Q.form_coreflection
  p.base k`, the pinned split group over \(k\) with root datum
  \((Y_{Q,n},\{n_\alpha\alpha^\vee\},X_{Q,n},\{n_\alpha^{-1}\alpha\})\).
  This is the dual of the modified root datum in Gan–Gao §5.1. Its roots are the modified
  coroots \(n_\alpha\alpha^\vee\in Y_{Q,n}\).
  `dualPinning Q n k` is its pinning `Dual.modifiedDualPinning`.
- `dualCentre Q n k` is the diagonalizable group \(D(Y_{Q,n}/Y^{sc}_{Q,n})\) over \(k\)
  (`Dual.modifiedDualCentreModel`), and `dualCentreHom Q n k` is its closed embedding into
  the dual group through the maximal torus \(D(Y_{Q,n})\) (`Dual.modifiedDualCentreHom`).
- `isSchemeTheoreticCenter_dualCentreHom` proves that `dualCentreHom Q n k` is a closed
  immersion representing the scheme-theoretic centre on every test scheme over \(k\). It applies
  `Dual.isSchemeTheoreticCenter_modifiedDualCentreHom` with its hypothesis
  `SplitRootKernelCenterStatement` supplied by the theorem `splitRootKernelCenter`
  (the common kernel of the roots of a split maximal torus in Conrad, Theorem 3.3.4).
- `isCentral_dualCentreHom` proves the centrality of the embedding by
  `IsSchemeTheoreticCenter.isCentral`.
- `dualCentrePointsEquiv Q n k` is the group isomorphism between the \(k\)-points
  `rationalPoints (dualCentre Q n k).toGrp` and the characters of
  \(Y_{Q,n}/Y^{sc}_{Q,n}\) with values in \(k^\times\). It is
  `Dual.modifiedDualCentrePointsEquiv` over `Spec k` itself, followed by the identification
  of the global units of `Spec k` with \(k^\times\) through `Scheme.ΓSpecIso`.

## The lattices of the pinning and of the dual datum

- `modifiedCorootLattice_eq_scaledCorootSpan` identifies `modifiedCorootLattice Q n`
  with `Dual.scaledCorootSpan` by definitional equality. This is the span of the coroots
  of the modified datum, which are the roots of the dual modified datum.
- `latticeQuotientCharacterEquiv Q n` is the resulting identity isomorphism between
  `LatticeQuotientCharacter Q n` and the complex characters of
  `Dual.modifiedDualCentreLattice`, the quotient \(Y_{Q,n}/Y^{sc}_{Q,n}\) written with the
  dual datum.

## Complex points

Here \(F\) lies in `Type`, the universe of \(\mathbb C\).

- `DualGroupPoints Q n` is the group `rationalPoints (dualGroup Q n ℂ)` of complex points
  of the dual group \(\overline G^\vee\).
- `dualCentreCharacter Q n` is the homomorphism
  \(\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\to Z(\overline G^\vee(\mathbb C))\)
  sending a character \(\chi\) to the complex point of \(D(Y_{Q,n}/Y^{sc}_{Q,n})\) with
  character \(\chi\), followed by `dualCentreHom Q n ℂ`. Its values lie in
  `Subgroup.center (DualGroupPoints Q n)` because the embedding is central
  (`IsCentral.map_mem_center`). `coe_dualCentreCharacter` records the underlying point.
- `dualCentreCharacter_injective` proves that distinct characters give distinct central
  points.

## Proofs

`dualCentreCharacter` composes `latticeQuotientCharacterEquiv`, the inverse of
`dualCentrePointsEquiv` and `rationalPoints.map`, then restricts the codomain using
`IsCentral.map_mem_center`. For injectivity, equal values give equal composites with
the centre embedding. The scheme-theoretic centre theorem makes the embedding a closed
immersion, so the proof cancels its underlying monomorphism of schemes over \(\mathbb C\)
and applies the injectivity of the two equivalences.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018). Section 5.1, printed pp. 212–213, gives the dual
  modified root datum \((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\), the dual group
  \(\overline G^\vee\) over \(\mathbb C\), and the formula for its centre as characters
  of \(Y_{Q,n}/Y^{sc}_{Q,n}\). Section 5.2, printed p. 213, uses the central inclusion
  for the pushout. The source ID is `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Brian Conrad, *Reductive group schemes*. The proof of Theorem 3.3.4, printed pp. 98–99,
  identifies the centre of a connected reductive group with a split maximal torus \(T\) as the intersection of the
  kernels of the roots on \(T\). The source ID is `conrad-2014-reductive-group-schemes`,
  SHA-256 `1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.
