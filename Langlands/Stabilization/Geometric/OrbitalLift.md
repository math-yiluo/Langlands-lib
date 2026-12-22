# Measure ratios for individual orbital lifts

Arthur, *A stable trace formula I. General expansions*, §1, pp. 18–19,
(1.4), relates the orbital integral of a lift to the linear form of its
basis index. Fix a component $j$ of the central height domain over $S$,
write $H$ for `Z.domain S j`, and let $x\in H$. A choice of
`OrbitalLift.QuotientMeasure x` gives a nonzero regular Borel measure
$\nu$ on $H_x\backslash H$ invariant by right translation. The subgroup
$H_x$ is `twistedCentralizer` with identity twist. The integral
`OrbitalLift.value` uses `TraceFormula.orbitalIntegral` on this quotient
with the restriction of the test to the component.

For a basis `D`, ordinary index $c$, and $a\in\mathbb C^\times$,
`D.OrbitalRatio c m a` requires that the orbit of $x$ modulo the central
torus is $c$, and that on the test space the integrand is integrable and
\[
 \int_{H_x\backslash H} f(j,g^{-1}xg)\,d\nu(g)
     =a f_G(c).
\]
This is the lift-to-basis direction of (1.4), with the invariant measure
on the orbit given by the conjugacy parametrization. Any additional
scalar in the chosen normalization of the basis vector is accounted
for by the ratio. `OrbitalRatio.unique` proves uniqueness for a fixed
measure and basis by evaluating the two equalities on a test where the
basis vector is nonzero. The module specifies the measure convention
and does not assert existence of the ratio for arbitrary proposed data.

For `Descent.RationalOrbit`, `heightPoint` is the tuple at $S$ of its
rational representative. The boundedness and archimedean conditions
place it in the height domain. `HasOrbitalRatio` uses the associated
`orbitalClass`, including in the unipotent case. Its underlying set is
the orbit of this lift by definition.

## Central multiplication

For $k$ commuting with all of $H$, `OrbitalLift.centralizer_mul` proves
$H_{kx}=H_x$ by cancellation. The conjugacy map through $kx$ therefore
descends to the original quotient. `conjugate_eq` computes it on coset
representatives, giving $k(g^{-1}xg)$. Thus `integral_eq` identifies
the integral at $kx$ with the same measure with the orbital integral at
$x$ of $y\mapsto f(ky)$. This is a pointwise equality of integrands and
also holds for the total Bochner integral before imposing integrability.
It gives the change of lift used for the central translates in Arthur,
*A stable trace formula III. Proof of the main theorems*, §2, p. 16.
