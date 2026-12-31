# Local densities under linear combinations and dilation

`regularDistributions` is the complex subspace of distributions satisfying
`DensityAt` at every point. To add the local representatives at a point,
intersect their two neighborhoods. Multiplication by a continuous compactly
supported test preserves integrability of the two densities there, so the
integral of their sum splits. Scalar multiplication passes through the
integral. On a one-point space the constant test $1$ spans the test space
and `zero_dim` represents $D$ by the constant $D(1)/\mu(Y)$.

The change of variables in `transfer` uses the scalar Haar formula
`UnitConjugation.map_smul_addHaar`. Suppose $E$ has density $d$ near zero
and agrees near zero with $f\mapsto D(B_s f)$, where $B_s f(y)=f(s^{-1}y)$.
Write $W$ for the intersection of the two neighborhoods and
$\delta=\operatorname{distribHaarChar}(s)^{\dim_F Y}$. For $f$ supported
in $sW$, the test $B_{s^{-1}} f$ is supported in $W$ and

$$
D(f)=E(B_{s^{-1}}f)=\int_Y f(sx)d(x)\,d\mu(x)
=\int_Y f(y)\delta^{-1}d(s^{-1}y)\,d\mu(y).
$$

The last equality uses the pushforward by multiplication by $s$. The
pushforward formula for $s^{-1}$ shows that the displayed density is
integrable on all of $Y$ when $d$ is. This gives the global integrability
required of a representative in `DensityAt`, with the representation
identity restricted to the new neighborhood.
