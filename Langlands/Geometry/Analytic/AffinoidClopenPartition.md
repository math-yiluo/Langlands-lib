# Full affinoid section algebras of clopen partitions

Let \(A\) be a presented affinoid algebra over a complete ultrametric
field. A locally constant map on its spectrum has finite image by
compactness. Its nonempty fibres are pairwise disjoint clopen sets.
`clopenFiberCover` enumerates this finite image and uses the clopen
Weierstrass chart of each fibre to give an actual finite cover of the
whole spectrum. On an empty spectrum the cover is empty.

The structural restriction maps identify \(A\) with the product of
the full section algebras of these charts. To prove surjectivity,
apply finite affinoid descent to a family of sections on the cover.
Any test domain mapping into two distinct fibres has empty locus,
so its algebra has just one element and the two restrictions agree.
For repeated fibre indices the inclusion morphisms agree.
The uniqueness in finite descent gives injectivity. Bounds of the
finitely many structural maps give boundedness into the product with
its supremum norm. The inverse bound is the finite-cover restriction
estimate from `DomainBoundedMapGluing`.

This is a finite-partition form of the Shilov idempotent theorem and
product decomposition in V. G. Berkovich, *Spectral theory and
analytic geometry over non-Archimedean fields* (1990), Theorem 7.4.1
and Corollary 7.4.2, printed pp. 135–136 (PDF pp. 149–150). The
enumeration, Weierstrass presentations and bounded equivalence are
derived using represented affinoid domains. In the coset disjoint
union of Berkovich's *Étale equivariant sheaves on p-adic analytic
spaces* (1995–1996 manuscript), Construction 1.1.2, printed/PDF p. 2,
the coset label on an affinoid spectrum gives such a locally constant
map.
