# Innerness and the particular triplets

`descentOuter` proves `DescentOuterStatement`, giving the exclusion
used in Mœglin–Waldspurger, vol. 2, VII.3.4, p. 790, for the foldings
of vol. 1, III.6.2, pp. 379–382.

First let \(q:G\to H\) be a group scheme homomorphism with a section
and let \(qf=gq\) for automorphisms \(f,g\). If \(f\) is conjugation by
\(x\), then \(g\) is conjugation by \(q(x)\). The proof `project` uses
`innerIso_hom_comp` and cancels the projection by composing with the
section.

For a finite separable extension \(E/F\), the Weil restriction of the
affine group \(H/E\) splits over \(\bar F\) as a product indexed by the
embeddings of \(E\) into \(\bar F\) over \(F\). Choose one embedding
and project onto that factor. The section is `piSingle` followed by the
inverse of `AffineWeil.embeddingProductIso`. Naturality of the splitting
shows that the induced automorphism of the factor is the scalar extension
of the original pinned automorphism. By `project` it is inner. The
Library lemma `Conventions.ArchOrbital.pinned_torus` then gives the
identity on the pinned torus. Compatibility of the pinning with root
characters and injectivity of the root map force its root permutation to
be the identity.
By `SplitPinning.Iso.baseChange_indexEquiv`,
this is the original root permutation over \(E\).

Over a number field all finite extensions are separable, so this
argument applies to the extension in `Triplet.Particular`. Changing
the origin composes the original automorphism with conjugation
by a rational point. After base change this multiplies the conjugating
point on the left by the extended point. Applying `project` to the
isomorphism in `Triplet.Particular` thus gives geometric innerness on
the restriction of scalars. The identity permutation has order one,
contradicting both possible orders in `ParticularDiagram`. At any inner
occurrence the geometric innerness hypothesis is part of `QuasiSplitInner`.
Membership in the exceptional locus would require `Particular`, so this
locus is empty.
