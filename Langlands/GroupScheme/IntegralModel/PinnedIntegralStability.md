# Stability of the integral points of a pinned realization

Let $M$ be an affine pinned model and $K$ a field over its base ring.
`AffinePinnedModel.fieldPinningSectionAut` sends a pinned automorphism $a$
of the field fibre to an automorphism of the group of sections of $M$.
It uses a choice of scheme isomorphism lifting $a$ from
`exists_lift_fieldPinning_aut`. Naturality of scalar extension of sections
and the defining equation of this lift give
`baseChange_fieldPinningSectionAut`. Namely, extending the resulting section
to $K$ gives the same point as first extending and then applying $a$.

Now take a nonarchimedean local field $F$, its inertia fixed field $E$,
the valuation ring $R$ of $E$ and an affine group scheme $G$ over $F$.
Let $D$ realize a split pinning of $G_E$ integrally via a model $H$ over a
copy of the integers and put $M=H_R$. For an $F$-automorphism $\sigma$ of $E$,
`SplitPinning.IntegralRealization.CompatibleAction.stable` proves that
`D.CompatibleAction` at $\sigma$ suffices for stability under $\sigma$.

Indeed, write an integral point as the image of a section $x_0$ of $M$.
Restrict $\sigma$ to $R$ and precompose the associated $R$-point of $H$ with
the induced scheme morphism. This is again over the integer base. The
resulting section $y_0$ of $M$ has the required projection on the generic
fibre by `sectionProjection_conjugate`. Apply `fieldPinningSectionAut` to
$y_0$ for the pinned automorphism in the compatibility condition. The
intertwining identity above and the equation in that condition identify
the image of this last section with the original point's Galois conjugate.

`SplitPinning.IntegralRealization.hasStableUnramifiedModel` combines this
calculation for every $\sigma$ with reductivity of the model of $D$. This
gives the hypothesis used for unramified descent, conditional on the
pointwise compatibility equations.
