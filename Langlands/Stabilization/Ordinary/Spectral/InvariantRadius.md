# Invariant radius forms and translation of the summation range

Arthur, *A stable trace formula I*, §§2–3, (2.2) and (3.2)–(3.4), pp. 26–27 and 36–38, defines the invariant forms by subtraction over the proper Levis. Proposition 10.5, pp. 141–142, uses this summation in the presence of the shift on p. 101. This module treats the connected ordinary input and the change of summation range.

## The level and its forms

Use `LeviInputs.Level`, its transforms `W` and the spectra `P`. The hypothesis `hJ` is the unrefined spectral summation on norm-one tests at each Levi. The weights in the recursion are `LeviSystem.weight`, the ratios of relative Weyl orders. The central projection and extension by the outside unit are those of `GlobalInput.JAt`.

`form` is `invariantAt W P t`, now as a complex linear functional. Indeed `GlobalInput.JAtLinear_apply` gives linearity of the leading term, and the lower terms are linear by induction through the maps `W.phi`. `hasSum_form` applies `hasSum_invariantAt`. Uniqueness of this sum proves linearity of the total `invariant W`, packaged as `total`.

`centralRadii P` is the union over the Levis of the radii of labels with the specified character on the kernel of central height. The radii use `infinitesimalRadius` in the given Cartan frames. On any other radius, each summand in the central selection is zero. The same induction through the proper Levis proves `zero_outside` and hence `support_form`. This is a support bound independent of the test. It makes no assertion of discreteness of the bounding set.

## Translation

Write $\delta$ for the additive shift in the radius variable. For a summable family $a$ indexed by $\mathbb R$, `shifted_sub` gives

$$
\sum_{t\ge 0}a(t+\delta)
 = \sum_{s\in\mathbb R}a(s)-\sum_{s<\delta}a(s).
$$

The proof subtracts the indicator of the lower range before reindexing by translation. `shifted` instead restricts the translated sum directly when the support is contained in $[\delta,\infty)$. Thus `hasSum_shifted` recovers the full invariant form under the sufficient bound on `centralRadii P`. At zero shift this bound follows from `centralRadii_nonneg`.

The shift of a particular auxiliary group and its support bound require identification of the infinitesimal characters in that transfer. The summation lemmas do not provide this identification, the multiplier estimate (3.3), or stabilization.
