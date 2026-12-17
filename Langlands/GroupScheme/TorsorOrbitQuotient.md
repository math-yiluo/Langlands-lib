# Subgroup orbits in an fppf torsor

Let $S$ be affine, let $G$ be affine over $S$, and let $i:H\to G$ be a
monomorphism on the underlying schemes over $S$, with $H$ flat and locally of
finite presentation over $S$. Suppose a homogeneous quotient $G\to Q$ for
$i$ is given as in `HomogeneousQuotientFromEmbedding.HomogeneousQuotient`,
with $Q$ quasi-affine. For a left fppf $G$-torsor $P$,
`FppfTorsor.exists_orbit_quotient` gives a quasi-affine scheme $Z$ over $S$
and a flat, surjective, locally finitely presented map $q:P\to Z$. On each
$S$-scheme $T$, the equality $q(x)=q(y)$ is equivalent to the existence of
$h\in H(T)$ with $i(h)x=y$. If $Q$ is affine, so is $Z$.

The proof combines the Library's free-action quotient and quasi-affine
representability descent. Restrict the left action along $i$. This action
is free by simple transitivity and the monomorphism hypothesis. Over the
total space of $P$ there is a tautological point $p$. Assign to any point
$x$ of the pulled-back torsor the unique element $g$ with $gx=p$.
The slice adjunction realizes this prescription as a morphism, and Yoneda
shows it is an isomorphism since the inverse on points sends $g$ to
$g^{-1}p$. If $ky=p$, then $i(h)x=y$ holds precisely when
$i(h)=k^{-1}g$. Thus the composite with the pullback of $G\to Q$ has
the same fibres as the restricted quotient sheaf map on every test.
`NormalQuotient.exists_restriction_iso` compares the two presentations.

The cover $P\to S$ is affine by `FppfTorsor.affine`, so the local model
$Q\times_S P$ is quasi-affine. Quasi-affine representability descends
by `FppfQuasiAffineRepresentabilityDescent.exists_representableBy_of_baseChange`.
When $Q$ is affine, comparison of the two local representatives and fppf
descent of affine morphisms give affineness of $Z\to S$. The class map
comes from full faithfulness of Yoneda. Its geometric properties and the
orbit description follow from `SchemeAction.QuotientRepresentation` and
`SchemeAction.quotientMap_eq_iff`.
