# Scalar extension of the localized analytification of a separated scheme

## Setting

Let $K$ and $L$ be complete nontrivially normed ultrametric fields in universe zero, with a normed $K$-algebra structure on $L$. Let $X$ be a scheme with a structure morphism $f\colon X\to\operatorname{Spec}K$ that is locally of finite type, and let $X_L$ be its scheme base change to $L$, with structure morphism `baseChangedStructure f`. `object K f` is the localized analytification of $X$, and `localizedFunctor K L` is the localized scalar-extension functor from analytic spaces over $K$ to analytic spaces over $L$.

The global isomorphism `schemeScalarExtensionIso` and its chart formula assume in addition that $f$ is separated.

## The global isomorphism

`schemeScalarExtensionIso K L f` is an isomorphism from the scalar extension of the localized analytification of $X$ to the localized analytification of $X_L$. Its two directions are glued from the domain isomorphisms `scalarExtensionChartDomainIso` of the module `SchemeAnalytificationScalarExtensionDomains`, one for each affine open $U$ of $X$. The domains on the two sides cover, and the domain isomorphisms and their inverses commute with the domain inclusions for nested affine opens. Since $f$ is separated, the intersection of the domains of $U$ and $V$ is the domain of their affine intersection, so the local maps agree on overlaps, and localized domain gluing gives the two global maps. Each composite is the identity because its restriction to every member of a domain cover is the identity, by the local inverse laws.

`schemeScalarExtensionIso_chartInclusion` states that on the scalar extension of the inclusion of an affine chart $U$, the global isomorphism is the chart comparison `chartScalarExtensionIso K L f U` followed by the chart inclusion of the preimage $U_L$.

## Sources

This is the separated, locally finite type case of the compatibility of analytification with ground-field extension in Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, p. 30 and Proposition 2.6.1, p. 51. The proof glues affine opens as in Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields* (1990), Theorem 3.4.1, pp. 63–64.
