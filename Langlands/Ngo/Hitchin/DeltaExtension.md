# Field extension invariance of δ

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Corollaire 4.9.4 (printed p. 70) and the opening paragraph of §5.6
(printed p. 100); source `ngo-2010-fundamental-lemma-published`. Ngô defines an
integer \(\delta(a)\) for every \(a\in\mathcal A^\heartsuit(\bar k)\) and treats
it as a function on the points of the base. This presupposes that the value
does not depend on the algebraically closed field over which a point is
represented.

The invariant is `Langlands.Ngo.Hitchin.cameralDelta X rs a ρ π hπ P F κ`, a
`GeometricDeltaFunction` on the generically regular open
`regularBase X rs a` (module `Langlands.Ngo.Hitchin.Delta`). It is the
fibrewise equivariant normalization defect of the split cameral curve with the
action of \(W\rtimes_\varphi D\) and coefficients given by \(\kappa\).

This file states the invariance and does not prove it.

## Statement

`CameralDeltaExtensionInvariantStatement`: let \(B\) be a scheme and \(X\) a
scheme over \(B\) whose structure morphism is smooth and quasi-compact. Let
\(A\) be a scheme over \(B\), \(\pi:T\to C\) a morphism of schemes over \(X\)
whose underlying morphism is finite, `rs` an open of \(C\), `Wₛ` a group
scheme over \(X\) acting on \(T\) by \(\rho\) with \(\pi\) invariant, and
`a : Parameter X C A`. Let \(W\), \(D\) be finite groups with
\(\varphi:D\to\operatorname{MulAut}W\), \(P\) a scheme over \(X\) with finite
structure morphism and deck sections `F : DeckSections P Wₛ φ`, and \(L\) a
finitely generated free \(\mathbb Z\)-module with an action \(\kappa\) of
\(W\rtimes_\varphi D\). Then
`DeltaExtensionInvariant (regularBase X rs a).left (cameralDelta X rs a ρ π hπ P F κ)`:
for algebraically closed fields \(K\), \(K'\), a geometric point
\(b:\operatorname{Spec}K\to\) `(regularBase X rs a).left` and \(e:\operatorname{Spec}K'\to
\operatorname{Spec}K\), the values at \(e\circ b\) and at \(b\) agree.

## Comparison with the source

- The statement needs neither a mark on the curve nor projectivity of \(X\),
  nor a base field. In `Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement`
  (Ngô's Lemme 5.6.1) the same invariance appears as the first conclusion,
  under the hypotheses of the pointed setting. Those hypotheses are needed
  there for the strata, not for the invariance.
- The hypotheses make the split cameral curve over the generically regular open
  locally of finite type and quasi-compact: it is finite over the family of
  curves (because \(\pi\) and \(P\) are finite), and the family is the base
  change of \(X\to B\). The statement is then the special case
  `Langlands.AlgebraicGeometry.FibrewiseDefectExtensionInvariantStatement` for
  the finite group \(W\rtimes_\varphi D\).
- No hypothesis on the characteristic is made: invariants of a finite group
  commute with field extension in every characteristic.
