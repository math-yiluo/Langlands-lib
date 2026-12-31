# Graph and relative Maslov extensions

Fintzen–Kaletha, arXiv:2611.31396v1, Definitions A.3.2 and A.3.4 on p. 78 and Lemma A.8.6(1) on p. 93, give the two extensions and the change from graph to relative coordinates. This module constructs them for an arbitrary homomorphism $\chi:QW(k)\to A$ to an abelian group, written multiplicatively. The definitions in A.3 use the projection to $QW(k)/I_k^3$. This module keeps $\chi$ as a parameter.

Let $k$ be a field with $2$ invertible and $V$ a finite-dimensional symplectic space with pairing $\eta$, in the same universe as $k$. Take `MaslovIdentities` as a hypothesis. For `GraphExtension` use $c=z$, the index of the three graphs for $(-\eta)\oplus\eta$. For `RelativeExtension` choose a Lagrangian $L$ and use $c=z_L$, the index of $L,gL,ghL$. The product is

$$ (a,g)(a',h)=(aa'\chi(c(g,h)),gh). $$

Both types use `NormalizedTwoCocycle.Extension`. Its `inl` and `projection` give the inclusion and projection with `range_inl_eq_ker_projection`, and `CentralTwoCocycle.inl_mem_center` gives centrality.

The quadrilateral $L\oplus L,\Gamma_1,\Gamma_g,L\oplus gL$ gives $b_L(g)$ as in `graphComparison`. Applying $\chi$ to `graphComparison_coboundary` gives the compatibility equation for `graphToRelativeData`. Since both end maps are identities, `MapData.toMulEquiv` gives the isomorphism

$$ (a,g)\longmapsto (a\chi(b_L(g)),g). $$

`graphToRelative_unique` assumes that every character $\operatorname{Sp}(V)(k)\to A$ is trivial. Any homomorphism of these extensions inducing both identities gives a cochain by evaluation on $(1,g)$. Its ratio with the displayed cochain is such a character by `CentralTwoCocycle.mapDataRatio`. Thus the homomorphisms agree on all pairs. This argument leaves the character hypothesis explicit, including in dimension two over $\mathbb F_3$, the exception in A.8.6(1).
