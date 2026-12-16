# Removing nonelliptic classes with prescribed discriminants

`KPTracePlace.finiteCut` proves `KPTracePlace.FiniteCutStatement`. At a finite
trace place, let $T$ be any finite subset of the field. There is a clopen,
conjugation- and scalar-invariant set $U$ of regular semisimple nonelliptic
elements containing every such element with Weyl discriminant in $T$.
`Removal.cut` replaces the linear test at $g$ by zero when $g^n\in U$, and
the covering test at $y$ by zero when its projection lies in $U$. Other
values are unchanged.

Suppose the original pair has vanishing regular nonelliptic orbital integrals
on the linear group and vanishing good regular nonelliptic orbital integrals
on the cover. Then so does the new pair. All irreducible admissible linear
traces for any Haar measure and all covering traces indexed by `Term` are
unchanged. The pair retains central-average matching for every choice of
central measures and linear central character for which it held originally.

## Construction and proof

This local refinement of the elliptic restriction in `KPTraceCutReplacement`
is designed to handle finitely many classes even when the test is nonzero
at singular elements. Over an algebraic closure, triangularization and the
formula for the diagonal discriminant show that a nonzero Weyl discriminant
forces distinct eigenvalues. Separability descends to the ground field.
Choose a clopen set of field elements containing $T\setminus\{0\}$ and
avoiding zero. Its inverse image by the discriminant is clopen and regular.
Within that inverse image the nonelliptic locus is clopen, by openness of
the regular elliptic and regular nonelliptic loci. This gives $U$ since the
discriminant is nonzero at every regular semisimple element, and both the
discriminant and ellipticity are invariant under conjugation and scalars.

On each orbit the multiplier is constant, so the orbital vanishing holds for
both the retained and the removed parts. The removed part has regular support
and its elliptic restriction is zero. On the linear side this uses the fact
that regularity of $g^n$ implies regularity of $g$, and that if $g$ were
elliptic then the regular power would also be elliptic. The two character
identities for elliptic restriction give zero trace for the removed part.
`Removal.cover_trace` works for every admissible representation with the
prescribed coefficient action. Finally the two central averages on a matched
orbit are multiplied by the same scalar, the indicator of $U^c$ at $g^n$.
This uses that central elements of the cover project to scalars and that the
star image of $g$ projects to $g^n$.
