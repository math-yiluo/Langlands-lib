# Scalar extension for presented affine schemes

## Setting

Let $K$ and $L$ be complete nontrivially normed ultrametric fields in universe zero, with a normed $K$-algebra structure on $L$. Let $X$ and $Y$ be objects of `separatedLocallyFiniteTypeOver K`, the full subcategory of schemes over $\operatorname{Spec}K$ whose structure morphisms are locally of finite type and separated. Let $A$ and $B$ be commutative $K$-algebras in universe zero. A `Presentation` $P$ of $X$ by $A$ consists of a finite polynomial presentation of $A$ over $K$ and an isomorphism $X\cong\operatorname{Spec}A$ over $\operatorname{Spec}K$; $Q$ is a presentation of $Y$ by $B$. The naturality statements concern a morphism $a\colon Y\to X$ over $\operatorname{Spec}K$ and a $K$-algebra map $\varphi\colon A\to B$ with $a$ corresponding to $\operatorname{Spec}\varphi$ under the two scheme isomorphisms. `localizedAnalytification`, `separatedOverBaseChange K L` and `localizedFunctor K L` are localized analytification, scheme base change to $L$ and localized scalar extension of analytic spaces.

## Declarations

`presentedAffineIso K P` identifies the localized analytification of the polynomial presentation of $A$ with the localized analytification of $X$. It is the affine test comparison `affineTestIso` followed by the analytification of the scheme isomorphism given by $P$. `presentedAffineIso_naturality` states that, for $a$ and $\varphi$ as above, the affine map given by $\varphi$ corresponds to the analytification of $a$. It follows from the naturality of the affine test comparison.

`presentedAffineScalarExtensionIso K L P` is an isomorphism from the scalar extension to $L$ of the localized analytification of $X$ to the localized analytification of the base change $X_L$. It is the composite of the scalar extension of the inverse of `presentedAffineIso K P`, the strong affine comparison `localizedScalarExtensionBaseChangeIso` for the polynomial presentation of $A$, and `presentedAffineIso` for the base-changed presentation of $X_L$ by $L\otimes_K A$. `presentedAffineScalarExtensionIso_naturality` states that these isomorphisms for $P$ and $Q$ commute with the scalar extension of the analytification of $a$ and with the analytification of its base change. The proof pastes the two instances of `presentedAffineIso_naturality` with the naturality of the strong affine comparison, `localizedScalarExtensionBaseChangeIso_naturality`.

The naturality statements apply to morphisms whose coordinate algebra maps are given in the chosen presentations.

## Sources

This is the affine part of the compatibility of analytification with ground-field extension in Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, p. 30 and Proposition 2.6.1, p. 51. The bounded chart model is that of Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields* (1990), Theorem 3.4.1, pp. 63–64.
