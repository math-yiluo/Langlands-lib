# Standard compact subgroups for unitary globalization

Let \(L/K\) be quadratic number fields, \(\beta\) a basis over \(K\)
and \(\sigma\) the nonidentity automorphism. Use the signed unitary
group of `UnitaryMatrixModel` in dimension \(d\).

## The lattice in global coordinates

For a finite place \(v\) of \(K\), `placeMatrixHom` takes a point
over \(K_v\) to its matrix in the defining representation on the
\(2d\) base coordinates. `integralSubgroup` pulls back the stabilizer
of the coordinate lattice. The lemma `mem_integralSubgroup_iff` unfolds
this condition to integrality of the entries of both the matrix and
its inverse.

The module also derives local finite type of the structure morphism
from the closed immersion into the smooth general linear group.
This supplies a finiteness condition used for adelic points.

## Standard level away from the prescribed place

Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, arXiv:1206.0882v5, Lemma 3.3.2(3), p. 56, uses a
vector fixed by a special maximal compact subgroup at each other finite
place. Lemma 7.2.1, p. 192, permits an extension unramified at these
places, and the proof of Lemma 7.2.3, p. 193, uses the standard
maximal compact level there. `IsStandardHyperspecial` specifies that
choice for \(d=\texttt{SplitBC.size b n}\).

The predicate requires ramification index one at every place over \(v\)
and requires \(K_v^{\mathrm{cpt}}\) to be open and compact. For every
bicontinuous identification of a p-adic field \(P\) with \(K_v\)
it tests the following pullbacks.

* For each `SplitComparison` the pullback by `points d` equals
  \(\mathrm{GL}_d(\mathcal O_P)\). Changing the projection preserves
  this subgroup since inverse transpose and conjugation by the signed
  antidiagonal both preserve it.
* For each `IsFieldAt` with quadratic p-adic field \(Q/P\), the
  pullback by `finitePointsHomeomorph` equals
  `QuasiSplitUnitary.integralModel P Q b n`, the stabilizer of
  \(\mathcal O_Q^d\).

The two alternatives use the presentations described by
`LocalPresentationsStatement` and `SplitLocalizationStatement`.
Those statements provide the existence assertions needed to apply
the tests. In either case the lattice is the standard one over the
integral closure of \(\mathcal O_{K_v}\) in the quadratic algebra.
This is a hyperspecial choice because the algebra of integers is
finite étale over \(\mathcal O_{K_v}\). Over an étale splitting cover
the isometry group of the signed unimodular form identifies with
\(\mathrm{GL}_d\) by projection, using the inverse transpose formula
for the second component. It therefore gives a reductive model.
This argument applies in residue characteristic two as well.

The lattice agrees with the coordinate lattice where \(\beta\) gives
an integral basis locally. This holds away from finitely many places
by commensurability of the global lattices. An arbitrary \(\beta\)
need not be integral at every unramified place. The module defines
the two tests separately and makes no hyperspecial assertion at
ramified places.
