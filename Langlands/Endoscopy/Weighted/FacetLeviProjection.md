# Levi components of parabolic elements in full fixers

`Facet.ProjectionStatement` states the projection property of full
fixers along a rational parabolic. It is taken from Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales
pondérées*, Ann. Inst. Fourier 59 (2009), §5.3, p. 1788. There, just
before formula (3), the Jacobian \(c_1\) is computed "en utilisant
l'égalité \(Q'_d\cap L_{d,v'} = L'_{d,v'}(U'_d\cap L_{d,v'})\)". The
module states the property and does not prove it.

## Statement

The data are those of `Facet.DoubleCosetsStatement` for a single field
\(F\), without the enclosing chart, and with the position \(v\) replaced
by an arbitrary position \(w'\):

- an inherited chart realization `Y : Inherited t S W v₀ e P` over a
  nonarchimedean local field \(F\) with finite residue field \(k\);
- the good characteristic bound `WaldspurgerGood N (ringChar k)` with
  `Module.finrank ℤ D.X ≤ N`;
- an invariant Euclidean frame `e` (`t.Invariant e`);
- the position conditions `t.Position v₀` and `t.Position w'`;
- a rational parabolic `J : Y.Parabolic T q`;
- a full fixer `D' : Y.At Z'` of the position \(w'\), for any residual
  action `Z'`. Here `D'.compact.K` is the group of all
  \(g\in G(F)\) with `Y.C.Fixes w' g` (field `Inherited.At.full`).

The conclusion is `J.Projects D'`. For \(l\in L(F)\) (the points of the
Levi `J.L.G`, mapped into \(G\) by `rationalPoints.map J.l`) and
\(b\in U(F)\) (mapped by `J.unipotent`):

\[
 lb\in G_{w'} \implies l\in G_{w'} .
\]

Since \(G_{w'}\) is a group, this implication is equivalent to the
equality

\[
 Q(F)\cap G_{w'} = (L(F)\cap G_{w'})\,(U(F)\cap G_{w'}) ,
\]

which is the form in which Waldspurger uses it.

## Relation to the source

In §5.3 the equality is applied inside a Levi subgroup \(L_d\) to its
parabolic \(Q'_d\cap L_d\) with Levi \(L'_d\), at the point
\(v'=n_R(v)\) obtained by moving \(v\) with a normalizer
representative. Waldspurger uses it without proof. The statement here
is the same property for any rational parabolic `J` of the chart group
and any position \(w'\) of the transport.

The statement is one of the two inputs to `Facet.DoubleCosetsStatement`.
The conjuncts `J.Projects U` and `J'.Projects U'` of that statement, and
the second half of each `Parabolic.Cells`, are instances of
`Facet.ProjectionStatement`: at the original position \(v\), and at the
target position of each cell motion. The other input,
`Facet.NormalizerCellsStatement`, is in `FacetNormalizerCells`.
