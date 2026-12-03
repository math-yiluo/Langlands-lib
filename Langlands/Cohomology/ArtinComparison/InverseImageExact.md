# Stalks and exactness of classical inverse image

Let \(X\) be a complex scheme locally of finite type and let \(R\) be a
commutative ring. For a complex point \(x\), `complexEtalePoint X x` is
`Scheme.pointSmallEtale` applied to the underlying map \(\operatorname{Spec}
\mathbf C\to X\). The natural isomorphism `inverseImageStalkIso` identifies
the ordinary stalk of `inverseImage X R` at \(x\) with the étale stalk at
this geometric point.

The proof uses the functor taking a local homeomorphism over \(X(\mathbf C)\)
to its set of lifts of \(x\). In the slice category this functor is
represented by the one-point space over \(x\). Its category of elements is
cofiltered by finite limit preservation. Density of the opens gives an
essentially small weakly initial family, and joint surjectivity of covering
sieves gives the point axiom. Restriction of this fiber functor to the opens
recovers the ordinary point, while restriction along `classicalSiteMap X`
recovers the specified étale point. The latter identification sends a lift
\(\operatorname{Spec}\mathbf C\to U\) to the corresponding point of
\(U(\mathbf C)\) above \(x\).

The skyscraper presheaf of a module is the product of copies of that module
indexed by the fiber functor. The two fiber identifications thus identify
the restriction of the skyscraper along the opens and along `classicalSiteMap`.
The opens equivalence gives the resulting isomorphism between the direct image
of the ordinary skyscraper and the étale skyscraper. Uniqueness of left
adjoints gives `inverseImageStalkIso`.

Stalks preserve finite limits of module sheaves, since they use filtered
colimits of modules. Ordinary stalks jointly reflect isomorphisms, so the
stalk identifications give `inverseImage_preservesFiniteLimits`. Inverse
image is also a left adjoint. Its preservation of monomorphisms, together
with the adjunction, gives `directImage_preservesInjectiveObjects`.

This is a stalk computation for the classical morphism of sites described
in J. S. Milne, *Étale Cohomology* (1980), III §3, discussion after Lemma 3.14,
printed p. 118 (PDF p. 132, `milne-1980-etale-cohomology`). It supplies the
exactness of classical inverse image used in the cohomology comparison.
