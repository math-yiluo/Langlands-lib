# The compact weighted integral at one elliptic datum

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.9, pp. 968–969, use the same elliptic parameters and transfer maps as
in VIII.3.1. Work in fixed measure coordinates. `D` is the stable test space
of the relevant elliptic Levi datum and `C` the ordinary ambient one.
`Dist D` is the linear dual of the test quotient. The intended inputs $δ$ are
stable geometric distributions with strongly regular support in the ambient
group. The algebra works for any space on which the indicated ordinary forms
are given. When using extensions to the full dual, only the values at allowed
inputs are needed. In the quasisplit inner case the source also allows
arbitrary geometric support.

`EndoscopicFamily.compactIntegral` takes a system $cI_H$ of ordinary compact
weighted forms on the groups used for stable subtraction. It first views a
test class as giving a linear functional of $δ$, applies the transfer sum
`theta` to these functionals and interchanges the two arguments again. Thus
the construction is linear in both arguments. `CompactIntegralStatement`
identifies the evaluation with

$$
\sum_s i_{M'}(\widetilde G,G'(s))\,{}^cS_{M'}^{G'(s)}(δ,f^{G'(s)}).
$$

Here the stable values are those of `StableSystem.stable` for the fixed
geometric input. The stable transfers use the matching rows and the
coefficients of `EndoscopicFamily`. The application uses all effective
elliptic parameters with multiplicity and stability on the lower quotients.

For the distinguished datum in the quasisplit inner case,
`principalIntegral` uses the subtraction on the ordinary test class for the
identity term and the proper transfers for all other terms. The same
statement gives this formula and its equality to the ordinary compact
weighted integral. It does not require stability on the top quotient.

`CompactIntegralSupportStatement` gives the implication for VIII.1.9(2)
using `StableSystem.StableSupportStatement` from VIII.2.5. In common support
coordinates for the input distributions, compact control modulo conjugation
of the ordinary forms implies compact control of the two sums at each fixed
test class. The sum over Levi data and independence of a distribution
presentation are separate from this single-datum construction.
