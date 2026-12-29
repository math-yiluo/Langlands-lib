# Components of fixed centres in the parameter sequence

Arthur, *A stable trace formula II. Global descent formulas*, §6, p. 79, uses an exact sequence beginning with the components of the two fixed dual centres after (6.6). This module computes the size of the image of the larger fixed centre in the twist group using that pair of component groups. It is a character-module calculation.

Let $X$ and $M$ be finitely generated abelian groups with absolute Galois actions $\rho$ and $\sigma$ over a number field. Assume smoothness of the representations on complex points. Let $p:X\to M$ be an equivariant surjection. Assume that each element of $\ker p$ maps to torsion in $X_\Gamma$. The direction of the map on complex points is from the centre with characters $M$ to that with characters $X$. Write $f$ for this map. Then `component_index` gives

$$
|\pi_0(\widehat X^\Gamma)|=
|\operatorname{im}(\widehat X^\Gamma\longrightarrow \text{twists}(f))|\,
|\pi_0(\widehat M^\Gamma)|,
$$

where $\widehat X=\operatorname{Hom}(X,\mathbb C^\times)$ and likewise for $M$. No freeness of the character groups is needed.

`fixed_iff` identifies the zero-coboundary condition with invariance of the character. The resulting projection `toComponents` is surjective. By `componentDuality`, `component_zero_iff` tests its kernel by evaluating a character on elements mapping to torsion in the coinvariants.

`lift_torsion` proves that $x$ maps to torsion in $X_\Gamma$ precisely when $p(x)$ maps to torsion in $M_\Gamma$. Indeed, the relations in $M$ come from the relations in $X$ by surjectivity and equivariance. If a multiple of $p(x)$ is a relation, subtract a lift of that relation from the same multiple of $x$ and apply the torsion assumption on the kernel. This proves that the inverse image of the larger identity component is the smaller identity component. Further, a character in the larger identity component kills $\ker p$, so factors through $M$. The descended character is invariant by surjectivity. Thus the larger identity component already lies in the image of the smaller fixed centre.

Finally quotient the larger component group by the image of the smaller fixed centre. The kernel on the larger fixed centre is exactly the image of the smaller fixed centre, by the preceding containment. By `ker_fixedMap` this is also the kernel of the map to the twist group. The first isomorphism theorem identifies the two orders, and the inverse image calculation identifies the order of the subgroup divided out.
