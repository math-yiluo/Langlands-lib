# A separating real spherical test in rank two

The construction is internal to the spherical comparison for $\mathrm{GL}_2$.
Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, §4.2,
pp. 167–169 (source `flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`),
uses pairs of Satake parameters of prescribed product in the discrete
comparison and imaginary twists on the continuous lines. The following
normalization uses the Library's standard spherical Hecke elements and the
bound in [KPUnitarySatakeExpansion](KPUnitarySatakeExpansion.md).

Let $F$ be a $p$-adic field of residue cardinality $q$, let $T_1$ be
`standardHeckeElement F 1 1`, and let $\lambda_j(s)$ be the standard
Hecke scalars of a rank-two parameter $s$. Define

$$
 M=1+2\sqrt q+\int |T_1(g)|\,dg,\qquad
 x(s)=\frac12+\frac{\operatorname{Re}(\bar\delta\lambda_1(s))}{2M}.
$$

Here $dg$ is `sphericalHaar F 1`. These are `kpRankTwoSatakeScale` and
`kpRankTwoSatakeCoordinate`. For $|\delta|=1$ and a parameter realized on
a unitarizable spherical representation, `kpRankTwoSatakeCoordinate_mem`
puts $x(s)$ in $[0,1]$ by bounding $|\lambda_1(s)|$ by the integral.

Suppose further that $\lambda_2(s)=\delta^2$. The conjugate spectrum equals
the inverse spectrum, so the reciprocal identity for the first scalar gives
$\overline{\lambda_1(s)}\delta^2=\lambda_1(s)$. Hence
$\bar\delta\lambda_1(s)$ is real. On this fixed determinant sector,
`kpRankTwoSatakeCoordinate_inj` proves that two such parameters with equal
coordinate coincide. Indeed, they agree on the first scalar, the top scalar
is prescribed, and the zeroth scalar is one. The standard scalars determine
the parameter.

For $R\in\mathbb R[X]$, `kpRankTwoSatakePolynomial` evaluates $R$ in the
spherical Hecke algebra at
$\tfrac12\mathbf 1+\tfrac{\bar\delta}{2M}T_1$.
`kpRankTwoSatakePolynomial_eval` gives $R(x(s))$ for every Satake character
of the parameter above, by commuting the character through polynomial
evaluation and using the reality identity.

For a pair $\delta e^{i\theta},\delta e^{-i\theta}$ with $|\delta|=1$,
`kpRankTwoSatakePolynomial_cos` computes the character on this same test
without a unitarizability hypothesis. The coefficient of degree one in the
Euler polynomial gives $\lambda_1=2\sqrt q\,\delta\cos\theta$. Thus the
value is $R(1/2+(\sqrt q/M)\cos\theta)$. The amplitude
`kpRankTwoSatakeAmplitude` lies in $(0,1/2]$ by
`kpRankTwoSatakeAmplitude_bounds`. Taking $\theta=\omega s+\theta_0$ with
$\omega\ne0$ gives the nonconstant affine cosine used for continuous
spectral lines. The results are local and assume the indicated parameter
data. They do not identify the transferred representations or establish a
global comparison of traces.
