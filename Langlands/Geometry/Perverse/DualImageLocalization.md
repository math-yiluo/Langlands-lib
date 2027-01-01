# Localizing the condition on Weil duals

Let $R_X$ be arithmetic Weil realization and $D_X$ Weil Verdier
duality. The object property `dualLifts` of a Weil complex $M$ says that
$D_X M$ belongs to the essential image of $R_X$. Pulling this property
back along $R_X$ gives `hasDualModel` on arithmetic complexes.

Both properties are triangulated and closed under isomorphisms. Indeed
the essential image of the full triangulated functor $R_X$ is
triangulated. Take its inverse image under $D_X$ and pass from the
opposite category back to the original category. One more inverse image
under $R_X$ yields the arithmetic assertion.

Verdier exchange $D_Y f_! M\simeq f_* D_X M$ shows that $f_!$
preserves `dualLifts` for separated morphisms of finite type. An
arithmetic model of $D_X M$ gives one of its direct image by
`realizationPushIso`. Properness identifies the two direct images, so
this also applies to closed pushforward.

For complementary open and closed immersions $j$ and $i$,
`hasDualModel.openClosed` applies the Weil localization triangle to
$R_Y K$. Its outside terms are $j_!j^*R_Y K$ and $i_*i^*R_Y K$.
Realization commutes with pullback, so arithmetic models of the duals
on both pieces suffice. Closure under extensions treats the middle term.
