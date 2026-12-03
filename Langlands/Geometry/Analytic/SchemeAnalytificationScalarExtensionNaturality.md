# Naturality of scalar extension for localized scheme analytification

## Setting

Let $K$ and $L$ be complete nontrivially normed ultrametric fields in universe zero, with a normed $K$-algebra structure on $L$. `separatedLocallyFiniteTypeOver K` is the full subcategory of schemes over $\operatorname{Spec}K$ whose structure morphisms are locally of finite type and separated. `localizedAnalytification K` is the localized analytification functor on this category, `separatedOverBaseChange K L` is the scheme base change functor from it to the corresponding category over $L$, and `localizedFunctor K L` is localized scalar extension of analytic spaces.

## Declarations

`schemeScalarExtensionIso_naturality` states, for a morphism $g\colon X\to Y$ of such schemes over $\operatorname{Spec}K$, that the isomorphisms `schemeScalarExtensionIso` of $X$ and $Y$ commute with the scalar extension of the analytification of $g$ and with the analytification of its base change $g_L\colon X_L\to Y_L$. The proof uses pairs of affine opens $U\subseteq X$ and $V\subseteq Y$ with $U\subseteq g^{-1}(V)$. The opens $U$ of such pairs cover $X$, so the scalar extensions of their chart domains cover the source. On each such chart the square reduces, by the chart formula `schemeScalarExtensionIso_chartInclusion` and the chart maps of analytification, to the affine square `chartScalarExtensionIso_affineMap`. Two maps that agree on every member of a domain cover are equal.

`scalarExtensionAnalytificationIso K L` assembles these isomorphisms into a natural isomorphism between localized analytification followed by localized scalar extension and scheme base change followed by localized analytification, as functors from separated schemes locally of finite type over $K$ to the localized analytic category over $L$.

## Sources

This is the functorial compatibility of analytification with ground-field extension in Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, p. 30 and Proposition 2.6.1, p. 51, for separated schemes locally of finite type.
