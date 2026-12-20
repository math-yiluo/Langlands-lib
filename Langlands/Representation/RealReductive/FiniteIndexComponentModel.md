# Admissibility and infinitesimal character of finite-index induction

Let $H=G^\circ$ and let $U$ be a normal finite-index subgroup containing $H$. `IsFiniteIndexComponentModel` asks for an action on the coefficient space extending the representation $\sigma$ of $H$ to $U$, and a surjective linear isometry identifying $\delta$ with the corresponding finite-index induced action. The definition packages the Hilbert model in `exists_cosetFiber_finiteIndex`. It places no irreducibility condition on either representation.

## Admissibility

Suppose $\sigma$ is admissible for the maximal compact of the identity component. For a continuous finite-dimensional representation of the full maximal compact, postcompose each intertwiner into $\delta$ with evaluation on the identity coset. This gives an intertwiner for the restriction to the connected group's maximal compact. If the resulting map vanishes, apply it after the inverse of each compact coset representative. Equivariance implies that all terms in `finiteIndexInduced_sum_section` vanish on the original intertwiner's image. Hence that image is zero. The injective map of intertwiner spaces gives the desired finite dimensionality.

## Infinitesimal character

`GKModule.CosetFiber.hasSpecifiedInfinitesimalCharacter` uses just the algebraic coset decomposition of a module $X$ and its identity coset $Y$. Assume inner type for $G$. If $Y$ has a specified infinitesimal character, $X$ has its pullback along the identification of the centers of the enveloping algebras.

Lie equivariance of the inclusion gives the scalar formula on its image by `lift_apply_map_of_intertwines` and `lift_comp_apply`. Compatibility of the two module actions intertwines a compact translate with the adjoint twist of the Lie algebra action. By `innerTypeEnvelopingCenter` the twist fixes every central element, so the formula holds on every translate. The sum of the translated projections is the identity, which proves the formula on $X$.
