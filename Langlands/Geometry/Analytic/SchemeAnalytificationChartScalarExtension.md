# Scalar extension of the affine charts of a scheme analytification

## Setting

Let $K$ and $L$ be complete nontrivially normed ultrametric fields in universe zero, with a normed $K$-algebra structure on $L$. Let $X$ be a scheme in universe zero with a structure morphism $f\colon X\to\operatorname{Spec}K$ that is locally of finite type. The scheme base change $X_L = X\times_{\operatorname{Spec}K}\operatorname{Spec}L$ carries the structure morphism `baseChangedStructure f` to $\operatorname{Spec}L$ and the projection `baseProjection f` to $X$. For an affine open $U\subseteq X$, `baseChangedChart f U` is its preimage $U_L$ in $X_L$, which is an affine open. The localized affine analytification of an affine open is formed from its chosen presentation `chartPresentation`. `localizedFunctor K L` is the localized scalar-extension functor from analytic spaces over $K$ to analytic spaces over $L$.

The scalar-extension isomorphisms take no hypothesis beyond these. The second scheme $Y$ in the naturality statement also lies in universe zero, and its structure morphism $f'\colon Y\to\operatorname{Spec}K$ is also locally of finite type.

## Declarations

`chartScalarExtensionIso K L f U` is an isomorphism from the scalar extension of the localized analytification of $U$ to the localized analytification of $U_L$. It is the composite of two isomorphisms. The first is the strong affine comparison `localizedScalarExtensionBaseChangeIso`, which compares the scalar extension with the affine analytification for the tensor-product presentation of $L\otimes_K\mathcal{O}(U)$. The second is `localizedIsoOfAlgEquiv`, applied to the inverse of the $L$-algebra equivalence `chartCoordinateBaseChange f U` from $L\otimes_K\mathcal{O}(U)$ to the coordinate ring $\mathcal{O}(U_L)$.

`chartScalarExtensionIso_restriction` states that these isomorphisms commute with the analytic maps given by an inclusion $U\subseteq V$ of affine opens and the inclusion $U_L\subseteq V_L$ of their preimages. `chartScalarExtensionIso_affineMap` states that they commute with the analytic map of affine charts given by a morphism $g\colon X\to Y$ over $\operatorname{Spec}K$ with $U\subseteq g^{-1}(V)$, and the map of preimages given by the base change of $g$. Both are proved from a single square of coordinate algebra maps. The coordinate algebra maps commute because the restricted projection squares commute, and the strong affine comparison is natural in algebra maps (`localizedScalarExtensionBaseChangeIso_naturality`). Affine functoriality then gives the square of analytic maps.

The module `SchemeAnalytificationAffineTests` defines `localizedIsoOfAlgEquiv`, the contravariant isomorphism of localized affine analytic spaces given by an equivalence of presented coordinate algebras.

## Sources

The comparison on affine charts is the affine part of the compatibility of analytification with ground-field extension in Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, p. 30 and Proposition 2.6.1, p. 51. The use of affine open charts follows Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields* (1990), Theorem 3.4.1, pp. 63–64.
