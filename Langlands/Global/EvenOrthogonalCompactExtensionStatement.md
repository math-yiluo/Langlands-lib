# Extending a special compact to an even orthogonal group

`Langlands.Global.EvenOrthogonalCompactExtensionStatement` states a local
input for using the spherical vectors in Arthur's Lemma 2.3.2(ii) in the
intertwining integral of the larger group. The namespace is
`Langlands.Global.EvenOrthogonalGroupScheme`.

## The compact on the Levi

Let \(F\) be a finite extension of \(\mathbf Q_p\) with ring of integers
\(\mathcal O\), and take \(d_u\in F^\times\). The flag with cuts \(c\) and
no wing gives a Levi in \(G=\mathrm{SO}_{2m+2}(d_u)\). For \(r=m-c.last\)
the block map identifies this Levi with
\[
 \left(\prod_{j\in c.ends}\mathrm{GL}_{c.width(j)}(F)\right)
   \times G_-(F),\qquad G_-=\mathrm{SO}_{2r+2}(d_u).
\]
`IsBlockLeviProduct` in `Langlands.Endoscopy.GenericIntertwining.ClassicalInducingModel`
specifies the matrix entries of the map in the coordinates used by the
inducing representations. The extension predicate requires a group
isomorphism with these entries.

Given a subgroup \(H\) of \(G_-(F)\), `IsSpecialCompactExtension F du c H U`
requires all three of the following properties.

* \(U\) is a special maximal compact subgroup of \(G(F)\) adapted to the
  standard torus, in the sense of `IsSpecialMaximalCompact`.
* \(G(F)=Q.P\,U\) for every \(Q\) in `localChamberParabolics F du c`.
  This includes the standard parabolic.
* Under the indicated block isomorphism, \(U\cap M(F)\) corresponds exactly
  to \(\prod_j\mathrm{GL}_{c.width(j)}(\mathcal O)\times H\).

## The existence statement

`EvenOrthogonalCompactExtensionStatement` quantifies over every such field,
rank, discriminant, flag of cuts and **given** special maximal compact \(H\)
of the residual group. It asserts existence of \(U\) as above. It also
requires the choice \(U=G(F)\cap\mathrm{GL}_{2m+2}(\mathcal O)\) when
\(p\ne2\), \(d_u\in\mathcal O^\times\), and \(H\) is the identity-lattice
stabilizer in \(G_-(F)\). `localIntegralSubgroup` expresses this stabilizer
by requiring the entries of both the matrix and its inverse to be integral.

At the indicated places the Gram matrices have unit determinant. The
matrix of the block map contains the linear blocks, their contragredients
in reversed coordinates and the residual isometry. Integrality of the
matrix and its inverse reduces to precisely the integral conditions on
these factors. The extra choice of \(U\) is included so that, for a global
discriminant and residual compacts integral almost everywhere, the
extensions can also be taken integral almost everywhere. At places over
two and places where \(d_u\) has nonzero order, only the three properties
of the extension predicate are required.

## Origin and scope

Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups* (2013), §2.3, p. 84, supplies a special-fixed vector for
the residual group and uses spherical data in the tensor of local
intertwining integrals. The statement here isolates the compatibility of
the two compacts needed to pass between these operations.

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 4.2.15(1), pp. 173–174, gives maximality among open bounded
subgroups for the bounded fixer at a vertex. See also their corrections
of 1 November 2024, pp. 27–29, in particular the amended list of axioms
in Definition 4.1.26. Example 4.2.16 illustrates the danger of inferring
the vertex condition just from maximal boundedness.

The prescribed extension is an additional assertion. In apartment terms
one must lift the residual special vertex to a special vertex of the
ambient apartment while arranging the standard lattice classes in the
linear factors. Restricting an already chosen compact of \(G(F)\) to its
Levi only gives the forward direction and does not supply this lift for
arbitrary \(H\). This module states the existence assertion without a proof.
