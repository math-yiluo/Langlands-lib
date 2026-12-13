# Cusp forms and the elliptic moment

`RealReductiveGroup.IsFullGroupCuspForm f` requires `⁰G = G` and membership of
`f` restricted to `⁰G` in `schwartzSpace` for some Iwasawa coordinates. For
every parabolic pair with nonzero nilradical, every `x,y` in the group and
every Borel structure and Haar measure on the nilradical subgroup, the function
`n ↦ f(xny)` must be integrable with integral zero.

For `h : R.zeroGroup = ⊤`, `RealReductiveGroup.cartanMoment h 𝔱 μ τ f Θ`
integrates over regular elements `t` of the compact Cartan subgroup with
measure `τ`. The integrand is the product of the absolute Weyl discriminant,
`Θ` at the lift of `t` by `fullSliceEquiv h`, and the integral of `f(x⁻¹tx)`
over `⁰G` with measure `μ`. There is no complex conjugation of `Θ` or division
by the Weyl group order. The definition uses Lean's total integral. The
applications require Haar measures with `τ` of mass one and a compact Cartan.

These are internal conventions for WP7A based on Wallach, *Real Reductive
Groups I* (1988), printed pp. 233, 322–325. Full conjugation measure allows
the moment to be defined without choosing a quotient measure.
