# A fixed building point for a translated filtration

`facetTameOrbitLattice` proves `FacetTameOrbitLatticeStatement` from
`FacetToralDescentKP`. Fix a normalized chart $C$ realizing the transport,
a rational apartment point $v$ and a geometric group point $a$. Let $L_d$
be the inverse image of the split bound at $(v,d)$ under $\operatorname{Ad}(a)$.
Assume the Waldspurger characteristic and rank bounds, a tame presentation
of $L$ and Galois stability at every rational depth. The proof works for
any valid building assignment satisfying unramified descent. It does not
need the separate tameness hypothesis on $v$.

## Descent of the chart and the translating element

`facetTameOrbitTranslate` gives a group point $g$ fixed over the tame field
and a rational apartment point $w$ such that
$$
 L_d(Y)\iff C.\mathrm{splitBound}(w,d,\operatorname{Ad}(g)Y).
$$
`Chart.exists_tamePointField` gives one finite tame Galois extension $l/F$
with ramification index $e$ and embedding $j$ in the separable closure for
which $C$ is rational and a section $b$ over $l$ has geometric image $g$.
This choice precedes the choice of the compatible Galois action on the
building. Write $J$ for `lieAlongEmbedding` along $j$.

## Full lattices at the translated point

`Orbit.split_lattices` uses the coordinate calculation of
`facetTameSplitFullLattice_of_chevalley` at the arbitrary point $w$.
`facetChevalleyDescent` gives coordinates over $l$ compatible with $J$.
Chart rationality and injectivity of $J$ express every Lie vector over $l$
in these coordinates. Apply `kpSplitChevalleyLattices` at $e w$ and depth
$e d$. The root thresholds satisfy
$ed-(ew)(\alpha)=e(d-w(\alpha))$, so `Chart.splitBound_expand_embedding_iff`
identifies the bounds with the split lattice formula over $l$. This gives
an apartment point $x'$ and section $h$ for which the bound on $JZ$ at
$(w,d)$ tests membership of $\operatorname{Ad}(h^{-1})Z$ in the lattice at
$x'$ and depth $ed$.

By naturality of the adjoint action, `Orbit.along_adjoint` identifies
$\operatorname{Ad}(g)JZ$ with $J(\operatorname{Ad}(b)Z)$. The preceding test
then uses $\operatorname{Ad}(h^{-1}b)Z$. Adjoint compatibility turns it into
$$
 L_d(JZ)\iff Z\in\mathfrak g(l)_{y,ed},\qquad
 y=(b^{-1}h)\cdot\mathrm{apartmentMap}(x').
$$
No assertion that $w$ is a Galois-fixed apartment position is needed.

## Fixedness and depth zero

For a compatible action $\rho$ and $\sigma\in\operatorname{Gal}(l/F)$,
`kpLatticePoint` reduces $\rho(\sigma)y=y$ to equality of the Lie lattices
at all rational depths $q$. Write a test vector as $\sigma Z$ using
surjectivity of the coefficient action. By `kpLieGaloisTransport`, its
membership at $\rho(\sigma)y$ is membership of $Z$ at $y$. The ramification
index is nonzero by tameness, so taking $d=q/e$ in the displayed equivalence
reduces the comparison to $L_d(JZ)$ and $L_d(J(\sigma Z))$. Lift $\sigma$
to an automorphism $\tau$ of the separable closure along $j$. Then
$J(\sigma Z)=\tau(JZ)$ by `lieAlongEmbedding_baseChangeGaloisEquiv`.
The given Galois stability of $L_d$ proves the equivalence.

At $d=0$ the lattice in the displayed formula is exactly `ToralDescent.atZero`,
and $JZ$ agrees definitionally with `ToralDescent.geometric` on the generic
Lie algebra. The reverse implication gives the required containment.
