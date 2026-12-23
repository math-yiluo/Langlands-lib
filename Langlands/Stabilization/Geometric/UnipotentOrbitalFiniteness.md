# Finiteness of the unipotent orbital indices

The restriction of the domain of J. Arthur, *A stable trace formula I.
General expansions*, §2, (2.8), to the identity part uses elliptic
unipotent orbital indices in each Levi. `finite_elliptic_unipotent`
derives their finiteness from finite lists of local conjugacy
representatives and a condition on the height domain. It applies to
the full group and separately to each Levi in `PlaceLevel.finite`.

By `UnipotentOrbitStatement`, an orbital class with unipotent index
contains a lift unipotent at every place of $V$. In each local component
choose a conjugacy representative from `UnipotentRepresentatives`.
Their tuples range over a finite product, and the tuples of component
indices also form a finite set.

The product of the conjugators need not belong to the domain
$G_V^Z$. `HeightCorrection.conjugator` multiplies this product by a
central element that puts it in the domain without changing conjugation.
`CentralHeightAt.correction` provides such elements when the local centre
at one place of $V$ surjects onto the real global character heights of
each component. Insert a central element with the inverse height at this
place and the identity elsewhere. The resulting product with the original
conjugator has trivial height, hence lies in the domain.

It follows that every class in question is the orbit modulo $Z_V$ of
one of the finitely many tuples. The proof of `orbit_eq_of_point`
checks independence of the representative using the inverse central
translation and inverse conjugator. Taking the image in the invariant
basis and restricting to elliptic indices finishes the argument.
The local finiteness and height surjectivity are external inputs. No
finiteness of the entire unipotent distribution basis is required.
