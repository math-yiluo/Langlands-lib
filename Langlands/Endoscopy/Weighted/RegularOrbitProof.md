# Regularity, filtration and fixedness on Levi orbits

`regularOrbit` proves [`RegularOrbitStatement`](RegularOrbit.md) for
any point and label equivalences satisfying the two formulas on
representatives in [`PairedOrbit`](PairedOrbit.md). Write \(T_R\) for
`toralTransport` over a field \(R\). The hypotheses make both character
lattice indices and \(2\) units in the point field \(K\) and the graded
coefficient field \(k\).

## Tests on some representative

`representative_iff` writes each point on the second side as \(T_K X\)
by surjectivity. Its orbit equals \(j(o)\) exactly when the orbit of \(X\)
equals \(o\), by the formula for \(j\) and injectivity. Thus it suffices
to compare the tests on \(X\) and \(T_K X\). Both comparisons use
[`PairedToralLabelProof`](PairedToralLabelProof.md).

* `MapsToralOrbits.regular_iff` reindexes all **ambient** roots by
  `exists_matching_lines`. For each matched pair `toralTransport_zero_iff`
  identifies the vanishing tests, hence also their negations. Only the
  orbit relation uses the Levi subgroup.
* `MapsToralOrbits.inPiece_iff` applies `toralTransport_piece_iff` at
  each rational depth \(r\). This compares the joint bound on all
  integral character evaluations. Its proof clears the pullback in
  both directions and cancels the product of the indices on the first
  nonzero graded coefficient of any value of depth less than \(r\).

## Tests on every representative

Let \(a,b\) be the character actions of a common element \(\gamma\).
For an additive endomorphism \(s\) of \(R\), `transport_changePoint` proves
\[
  T_R(s\circ X\circ a^{-1}) = s\circ (T_R X)\circ b^{-1}.
\]
For a character \(x\) on the second side, put \(m=\texttt{secondIndex}\,\psi\).
By the definition of the relative index, the rational pullback of \(mx\)
is an integral character \(y\) on the first side. Compatibility at
\(\gamma^{-1}\) says that \(b^{-1}(mx)\) pulls back to \(a^{-1}y\).
Applying `toralTransport_eval` to these two pairs gives the common
value \(s(X(a^{-1}y))\) at \(mx\). Both sides are additive and \(m\) is
a unit in \(R\), so they agree at \(x\).

`fixed_iff` reindexes the universal quantifier over representatives
by a surjective transport. Equivariance identifies the changed
representatives, and injectivity on orbits identifies both orbit
equalities in the fixedness test. `MapsToralOrbits.isFixedBy_iff`
uses this argument over \(K\). `MapsLabelOrbits.isFixedBy_iff` uses it
over \(k\) on lists. The map \((r,Z)\mapsto(r,T_k Z)\) is surjective,
so mapping it over a list is surjective too. It keeps \(r\) unchanged,
so the two compositions of list maps use the same \(s_r\) at each
entry. No change of values needs to be invertible.
