# Semilinear actions on points of an integral realization

Let $F$ be a nonarchimedean local field, $E$ its inertia fixed field and
$R$ the valuation ring of $E$. Suppose $G$ is affine over $F$ and $D$ is an
integral realization of a split pinning of $G_E$. Write $H$ for the original
pinned model over a copy of the integers, $M=H_R$ and $i:M_E\simeq G_E$
for the given pinned identification.

`SplitPinning.IntegralRealization.CompatibleAction` expresses the following
condition on an individual $F$-automorphism $\sigma$ of $E$. There is a
pinned automorphism $a$ of $M_E$ such that
$$
    \sigma(i(x))=i(a(y))
$$
whenever the projections of $x,y\in M_E(E)$ to $H$ satisfy
$\pi(y)=\pi(x)\circ\operatorname{Spec}(\sigma)$. Here the action on the
left is `rationalConjugate` coming from $G$ over $F$. This condition separates
the coefficient action from the automorphism of the pinned group. It makes
no compatibility demand between the choices of $a$ for different $\sigma$.

The auxiliary construction works over any tower of schemes $U\to T\to S$.
`IntegralModel.sectionProjection` forgets both pullbacks of a section.
`sectionProjection_injective` expresses
[`Descent.section_ext_pullback_tower`](SemilinearPoints.md) as injectivity
of this projection. `conjugateSection` transports precomposition by an
endomorphism of $T$ over $S$ through `baseChangeBasePointsEquiv`.
`sectionProjection_conjugate` computes the projection after extension to
$U$ by composing the first projections of the pullbacks. This gives
precomposition by any endomorphism of $U$ commuting with the one on $T$.

For the tower used here, `integerEnd` restricts $\sigma$ to $R$ by the
invariance of the image of $R$ in $E$. `spec_integerEnd` gives the square from
[`Descent.FiniteUnramified.fixedIntegerBaseAut_generic`](../Descent/FiniteUnramifiedAutomorphismLift.md)
for this ring homomorphism. `spec_map_integer_base` uses uniqueness
of ring homomorphisms from the integers to verify the condition over the
original base. These are direct consequences of the integral realization
and the pullback description of its points.
