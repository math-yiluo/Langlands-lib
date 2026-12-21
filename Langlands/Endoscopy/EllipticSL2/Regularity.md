# The transfer function on the regular set

Use the torus topology induced by the embedding in $\mathrm{SL}_2(F)$.
For $z=a+b\sqrt d$ of norm one, `torusDiscriminant` is $4db^2$.
This is the [trace discriminant](Discriminant.md) in torus coordinates.
It is continuous and for nonsquare $d$ in characteristic zero it is
nonzero at every regular point ($b\ne0$).

Suppose there are two norm classes (`LocalClasses`) and $u$ is a nonnorm.
The expansion `regularTransfer_expand` puts the [regular formula](RegularTransfer.md)
in the form
$$
  \kappa(t)L\kappa(b)\sqrt{v(4db^2)}
  \left(\frac{I_0(z)}{dt(T)}-\frac{I_1(z)}{dt(T)}\right),
$$
where the $I_i$ are the [group integrals](GroupIntegral.md) for the two
representatives and $v$ is the chosen absolute value. This is the elliptic
orbital difference in Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, pp. 58–59, (2.5.1), with the [normalization parameters](Factors.md)
left explicit.

Assume $F$ is a proper nontrivially normed field of characteristic zero and
$v$ is continuous. The quadratic weight is locally constant off zero.
Indeed squaring has invertible strict derivative at $1$, hence the squares
contain a neighborhood of $1$. Multiplicativity transports the assertion
to any nonzero point. For nonarchimedean $v$, the strong triangle inequality
also gives local constancy of $v$ off zero.

Using [uniform support](UniformOrbit.md), `regularTransfer_continuousAt`
now proves continuity at each regular point for continuous compactly
supported tests and a group measure finite on compact sets.
`regularTransfer_eventually_eq` proves local constancy there for locally
constant compactly supported tests and nonarchimedean $v$. Both assertions
concern the regular set only.
