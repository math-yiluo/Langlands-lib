# Factoring the weighted operator and its trace family

`IntertwiningFamily.rationalWeightedCharacter_statement` proves all three parts of
[`RationalWeightedCharacterStatement`](RationalWeightedCharacter.md) in
`Langlands.Stabilization.Local.Archimedean`. The operator identity is the one
immediately after (2) in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, IX.5.4, p. 1068. The normalizations come from IX.5.1,
pp. 1064–1065, and the operators and weighted characters from IX.5.2,
pp. 1065–1066 (source `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## The scalar in the operator identity

Fix a chamber index \(P'\). Write \(d=F.\mathrm{imag}(\Lambda)\) for the
increment denoted by \(\Lambda\) in MW, and set \(t=\lambda\),
\(m=t+d/2\), \(e=t+d\). Denote the backward and forward factors by
\(b_s=\rho_{P\mid P'}(\pi_s)\) and \(f_s=\rho_{P'\mid P}(\pi_s)\).
Then `RhoNonvanishing` requires \(b_t,b_m,f_t,f_m,f_e\) to be nonzero.
Only four of them occur in the final scalar
\[
 q=b_t b_m^{-1} f_m^{-1} f_e=F.\mathrm{rhoFamily}(P',t,\Lambda).
\]
The fifth, \(f_t\), appears when inverting the partially normalized operator.

In `ringInverse_smul`, the image of a nonzero complex number \(c\) in the
algebra is a central unit with inverse the image of \(c^{-1}\).
`Ring.inverse_mul` therefore reverses the factors in the inverse of
\((\operatorname{algebraMap} c)x\). Moving the scalar back to the left gives
\[
 \operatorname{Ring.inverse}(c\mathbin{\bullet} x)
 =c^{-1}\mathbin{\bullet}\operatorname{Ring.inverse}(x).
\]
This also works for a nonunit \(x\), for which `Ring.inverse` is zero.
In particular the inverse of \(R^{\mathrm{rat}}_t=f_t^{-1}\mathbin{\bullet}J_t\)
is \(f_t\mathbin{\bullet}J_t^{-1}\) in this convention.

For the normalizing factors, `muRat_eq` uses
\((\rho^{-1}r)^{-1}=\rho r^{-1}\) in each direction to give
\(\mu_s^{\mathrm{rat}}=b_s f_s\mu_s\). This uses only the inverse laws in
\(\mathbb C\) with \(0^{-1}=0\), so even a vanishing \(r\) is allowed.
After these substitutions, `operator_eq` collects the scalars on the same
ordered product \(J_t^{-1}J_e\). The scalar multiplying this product in
\(q\mathbin{\bullet} M^{\mathrm{rat}}\) is
\[
 (b_t b_m^{-1} f_m^{-1} f_e)
 (b_t f_t\mu_t)^{-1}(b_m f_m\mu_m) f_t f_e^{-1}
 =\mu_t^{-1}\mu_m.
\]
Expanding the inverse of the product and cancelling just the five nonzero
values gives the scalar in \(M\). No operators change order.

## The coefficient near the origin

Let \(T\) and \(T^{\mathrm{rat}}\) be `traceFamily` and `ratTraceFamily`.
Right multiplication by \(I\) and the functional `tr` are complex linear, so
`traceFamily_eq` gives \(T_{P'}(\Lambda)=q_{P'}(\Lambda)T^{\mathrm{rat}}_{P'}(\Lambda)\)
where `RhoNonvanishing` holds.

For `weightedCharacter_eq` this hypothesis holds eventually along `approach R a`
for each \(P'\) in `parabolics R a`. Finiteness lets `Filter.eventually_all_finset`
make it simultaneous. At each such \(x\), substitute the trace identity at
\(\Lambda=\mathrm{innerSL}_{\mathbb R}(x)\) in every term of `cM`, keeping
its weight \(\theta_{P'}(i\Lambda)^{-1}\). The sums for \(T\) and the
pointwise product \(qT^{\mathrm{rat}}\) agree eventually. By `Filter.map_congr`
they send the approach filter to the same filter on \(\mathbb C\). Applying
`Filter.lim` gives equal `coefficient` values by the definition of `limUnder`.
This proves the equality without establishing convergence or interchanging an
operator limit with a trace.

## The rational trace family on the full dual

Now assume nonvanishing at every parameter for each chamber and `IsFamily`
for both \(T\) and \(q\). By `rhoFamily_ne_zero`, the four factors of \(q\)
give a nonzero product. Thus on each chamber
\[
 T^{\mathrm{rat}}_{P'}=T_{P'}\,q_{P'}^{-1}.
\]
`isFamily_ratTraceFamily` proves smoothness on the real dual using `ContDiff.inv`
and `ContDiff.mul`. At a parameter annihilating the common wall normal of two
adjacent chambers, their values of \(T\) agree and their values of \(q\) agree.
Taking reciprocals and multiplying gives the required wall equality for
\(T^{\mathrm{rat}}\). These are the two clauses of `GMFamily.IsFamily`.
