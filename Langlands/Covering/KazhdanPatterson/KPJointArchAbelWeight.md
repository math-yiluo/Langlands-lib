# Extending the archimedean weight through scalar diagonals

For an infinite place $w$, write $Z$ for `abelPlaceHeight` and $\ell$ for
`jordanLocalLog`. Define `archAbelWeight` by the lower shear formula from
`KPJointAbelBoundary`,

$$ V(d,x,g)=Z(g)+Z(\bar n(dx^{-1})g)-\ell(x). $$

The field inverse and real logarithm both take value zero at zero in this
formula. Consequently $V$ is defined for all $d,x\in F_w$ and is continuous
in $d$ for fixed $x,g$. At $x\ne0$ and $d\ne0$ it agrees with the regular
weight. At $d=0$ its value is $2 Z(g)-\ell(x)$. The values at $x=0$ have
no effect on integration against additive Haar measure on the adeles, since
the preimage of zero under projection at $w$ is null.

`integrable_archAbelWeight` proves integrability after multiplying by a
continuous compactly supported test on the adeles times a parameter space
with finite measure. The matrix $g$ depends continuously on the parameter.
For nonzero $d$ one has almost everywhere equality to the continuous regular
weight. For $d=0$ one uses `integrable_jordanLogMass` for the logarithm.

`continuous_archAbelWeight_integral` allows the test to vary in a jointly
continuous family with compact support on the product of all variables.
Here the matrix parameter space is compact, the additional parameter space
is first countable and $d$ is any continuous function of that additional
parameter. The integral varies continuously even at $d=0$.

The proof uses the scaling law
$V(ad,ax,g)=V(d,x,g)-\ell(a)$ for $a,x\ne0$. On a bounded range of $d$,
scaling by a fixed element brings the relative differences into the unit
ball. The regular estimate of `KPJointArchAbelLimit` and the explicit
formula at zero then give $|V|\le C+|\ell(x)|$ uniformly on compact
matrix sets. The joint support bounds the range of $d$ relevant to the
integral. A compactly supported continuous cutoff on the projection of the
support times a uniform bound for the tests gives a common majorant. Its
product with the logarithm is integrable by `integrable_jordanLogMass`,
so dominated convergence gives continuity.
