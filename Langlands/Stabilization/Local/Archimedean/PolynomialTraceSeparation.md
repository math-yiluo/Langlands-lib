# Uniqueness for coefficients of polynomial growth

`PolynomialTraceSeparationStatement` gives a sufficient criterion for the
uniqueness after (3) in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. II, IX.8.4, p. 1119, used at the end of IX.8.7,
p. 1135. It applies to the spectral coefficients at a fixed regular torus
element. The derivation here uses multipliers to pass to the bounded
integrable case.

For a `WeylTrace` on an affine spectrum `S`, `PolynomialGrowth` requires
continuous coefficients with a bound $C(1+\|x\|)^N$ on each plane. The
constants and degrees can depend on the plane. `Multipliers` requires, at
each point of each plane, a family $\rho$ nonzero at that point which is
continuous and rapidly decreasing on each plane and invariant under Weyl
transport. Multiplying the full family of character evaluations of each
test by $\rho$ must give the character evaluations of another test. This
is an explicit spectral hypothesis on the test space. The statement does
not construct Paley–Wiener multipliers or infer their existence from bounded
character approximation.

Assume these multipliers and `AffineSeparationStatement`, with the measure
and approximation hypotheses in `WeylTrace`. Two polynomial growth families
which are symmetric and represent the same functional agree everywhere.
`Represents` includes integrability of each coefficient times the character
and convergence of the resulting sum for each test. The symmetry is that of
`AffineSpectrum`, with the character multiplier $r^{-1}$ for linear traces
when $g\sigma=r\sigma_g$. This coincides with the printed factor $r$ of
IX.8.4 (3) when $r^2=1$.
