# Rank of the spectral cover

The spectral equation for $\mathrm{GL}(r)$ in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.4.1 (p. 59), is monic of degree $r$. Its
family version is used in §5.1 (pp. 90–91). Here $r=n+1$, and no
reducedness, smoothness or field hypothesis is needed for the rank.

`universalPolynomial` uses the ordered coordinates on relative affine space
as coefficients. `forgetRoot_presentation` proves that `forgetRoot` presents
its root scheme. Indeed, evaluating the polynomial after a map on global
functions is the same as evaluating with the pulled back coefficients,
by the recurrence. The incidence equation gives the universal root.
Two maps with the same coefficients and root agree because inserting that
root recovers their entire coordinate tuple, and their base maps agree.
Conversely, inserting any solution in the last slot gives a lift by the
universal property of affine space and `coefficients_insert`.

`RootPresentation` now gives finiteness, flatness and the degree formula.
At any point the ring of global functions is nontrivial by the prime ideal
associated to that point. Thus the natural degree is $n+1$ there. The
positive rank also gives surjectivity.

For an equivariant finite flat morphism of constant rank, `twisted_finrank`
chooses a framed neighborhood of each point of the twisted target. The
pullback to that neighborhood is also a pullback of the original map by
`Dilation.Equivariant.isPullback_chart`. Rank commutes with both pullbacks,
so the rank on the twist agrees with the original constant. This computes
`incidenceMap_finrank`. The finite, flat and surjective properties pass to
the twist by the corresponding results in `LineTwistProperty`.

Finally the defining pullback square for `π X a` gives `π_finite`, `π_flat`,
`π_surjective` and `π_finrank`. In particular the spectral curve is a finite
flat surjective cover of the curve family of constant rank $n+1$.
