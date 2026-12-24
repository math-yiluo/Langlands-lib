# Character samples from common profiles and places

Arthur, *A stable trace formula III*, §5, Lemma 5.1, pp. 65–66, passes from individual local characters to the discrete expansion (5.1) at fixed height. Here a family of tests $a(f)$ has a local transform $\varphi(f)$ on $X$. `PointExpansion` expresses an individual character value on $a(f)$ as a linear combination of finitely many evaluations of $\varphi(f)$. Different characters can use different points.

## One family

`Site.finite_samples` fixes a radius and a subset $J$ of its support. Assume individual expansions for the characters in $J$ and a choice $r(f)$ preserving the transform such that $a(r(f))$ has common compact profiles. The choice need not be linear. With `FiniteProfiles` on every component, `Site.finite_family_support` gives a finite set $U$ of classes visible on these representatives.

For each member of $U\cap J$, choose an individual expansion and take the union of the sets of points. Vanishing of $\varphi(f)$ on this union forces the corresponding character values to vanish. For $\pi\in J$ outside $U$, the expansion gives the same value on $a(f)$ and $a(r(f))$, and the latter vanishes by definition of $U$. Thus a single finite set suffices for all of $J$.

## Proper transfer

`Diagram.CommonPlaces` asks for an admissible set of places with the stated inertia density such that only classes unramified outside it can have nonzero transfer on any family member. Elliptic finiteness in the diagram bounds the union of the active classes over the family.

`ProfileDescent` concerns a class of families indexed by the site, grouping map and radius. It assumes the conditions above at the specified label, the lower slice kernel condition, and closure under a choice of lifts for each active proper transfer. `ProfileDescent.sampled` inducts on the rank of the site. It uses the ordinary sample set and the finite set of active classes at the current site, then applies the induction hypothesis to the chosen lifts at the pushed grouping map and shifted radius. This supplies `Sampled` for use in `ComponentSamples` of `SampledSpectrum`. The conditions on the families must still be proved in applications.
