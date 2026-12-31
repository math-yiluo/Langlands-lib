# The relative character along the connected centralizer

In Langlands–Shelstad (1987), §3.4, p. 26, the relative pairing uses the
class of $s_U$ in $\pi_0(\widehat U^\Gamma)$. To handle the multiplier of
§1.2(iii), `Weil.LS.relative_values` compares the full predicates defining
this pairing. It keeps the original $H^1(F,U)$ class. Its main step is
constructing a correction to $s_U$ for each set of geometric witnesses in
[`IsSUElement`](InnerForm.md).

Write $l,r$ for the maps from the two preimage tori to $U$ and $\varphi$
for the comparison of their geometric cocharacter lattices. `Coordinates`
records the properties of the two families $t_w,t'_w$ obtained from
[`family`](WeilLSCoordinates.md). Denote their restrictions to the
preimage tori by $a_w,a'_w$. By
[`exists_scTorusPoints_cocharacterEval_conj`](SUElementUniqueness.md),
$\varphi$ is realized on cocharacter evaluations by a single conjugation.
Thus [`projection`](WeilLSProjection.md) gives an integral map $p$ with
$p l_*=\varphi$ and $p r_*=1$. In `quotient_multiplier` set
$$
  \chi_w(m)=a'_w(p m),\qquad m\in X_*(U_K).
$$

The right restriction is $a'_w$. To see that the left one is $a_w$, use
[`surjective_pinned`](WeilInnerDual.md) to write the image of each left
cocharacter in the common pinned coordinates. The two transports of the
multiplier have the same image $w$ by `pinned`, hence agree by injectivity
of the pinned dual torus embedding. The equations for $\varphi$ and the
two admissible embeddings give $a'_w(\varphi\nu)=a_w(\nu)$. Furthermore,
$p$ kills the saturation of the image of $r_*\varphi-l_*$, so $\chi_w$
is trivial there as required by `IsSUElement`.

Both restrictions are Galois fixed. Although $p$ is only geometric, the
family $\chi_w$ starts at one and varies continuously in every coordinate.
Thus [`quotient_fixed` and `neutral`](WeilLSComponent.md) put $\chi_w$ in
the identity component of $\widehat U^\Gamma$.

By [local torus duality](../LocalDuality/TorusDualityProof.md), the value
of the pairing depends only on the component. Hence `pairing_mul` keeps
the value when a dual witness $\kappa$ is replaced by $\chi_w\kappa$.
Multiplying by $\chi_w^{-1}$ gives the converse. This proves equality of
the two predicates, including when neither has a witness.
