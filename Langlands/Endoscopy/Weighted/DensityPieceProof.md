# Moving orbits with a unipotent density: the proof

`Langlands.Endoscopy.Weighted.Unramified.densityPiece` proves
[`DensityPieceStatement`](DensityPiece.md), the conjunction of
`DensityActiveStatement` (proved by `densityActive`) and
`DensityPresentationStatement` (proved by `densityPresentation`). The
statement belongs to the comparison of a unipotent orbit and a radical in
Arthur, *The local behaviour of weighted orbital integrals*, §§5–6,
pp. 245–253, as used for Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195. The proof only uses the
given data. It constructs nothing beyond the chart `Q.chart D` of
[`DensityChart`](DensityChart.md) and a product of measure preserving maps.

Throughout, $p=(x,(x',z))$ is the variable of the joint measure $\pi$ of
the coordinates `Q`. Its first marginal is the unipotent measure $\nu$
(`Q.joint.1`). Write $z_b(x)=a(b)\xi(x)$ and $c_x(n)$ for
`radicalChange R.χ (z_b(x)) n`. By definition of `OrbitChart.pull` and of the
chart, `(Q.chart D).pull b y p n` is the test `A.test b y x` at
$n^{-1}z_b(x)n$, and the chart map sends $(p,n)$ to `A.e (p.2, n)`.

## Two lemmas on the radical change

`RadicalOrbit.map_radicalChange_of_compatible` is the Jacobian of the
radical change at a compatible point. Let $\xi$ satisfy `R.Compatible`, with
unipotent part $U$, and let $\det(1-T_b)\neq 0$. Then the image of the Haar
measure `du` under the radical change at $a(b)\xi$ is
$|\det(1-T_b)|^{-1}\,du$, for the absolute value
`LocalField.residueNormalizedAbsoluteValue`. Because $\xi$ commutes with $a(b)$, $U$ commutes with $T_b$.
Since $U-1$ is nilpotent, `RadicalNormalization.det_one_sub_mul` gives
$\det(1-UT_b)=\det(1-T_b)$. Moreover $1-UT_b$ is $v\mapsto
v-(a(b)\xi)^{-1}\cdot v$ on the radical. `radicalChangeStatement` at the
point $a(b)\xi$ with this endomorphism gives the image measure. The
argument is the one in the module `RadicalTermsProof`.

`RadicalOrbit.conj_eq_mul_radicalChange` is the group identity
$n^{-1}zn=z\,c(n)$ for $z$ in the Levi and $n$ in the radical. Here
$c(n)=(z^{-1}nz)^{-1}n$ by the definition of `radicalChange`. The
identity is proved by `group`.

## The active part

Fix `Q` and `D`. `densityActive` takes $b$ in the intersection of three
sets: the generic neighbourhood of `A.support`, the set `positions F S`, and
the neighbourhood of `radicalRoots` where $b$ in general position gives
$\det(1-T_b)\neq0$. Fix a compact parameter $y$. The conditions of
`A.support` hold for $\nu$-almost every $x$. `QuasiMeasurePreserving.ae` for
the first marginal turns this into a condition for $\pi$-almost every $p$,
evaluated at $p.1$. Intersect it with `Q.agree` and `Q.compatible`.

At such a point $p$ with $x=p.1$, the first clause of `A.support` says:
for almost every $n'$, if $x\notin T$ then the test at $z_b(x)n'$ vanishes.
By the first lemma, the image of `du` under $c_x$ is a positive multiple of
`du`, so this property holds almost everywhere for that image
(`Measure.ae_smul_measure`). `Measure.tendsto_ae_map` then gives it at
$n'=c_x(n)$ for almost every $n$. Suppose the pulled back test at $n$ is
nonzero. If $x\notin T$, the second lemma rewrites the pulled back test as
the test at $z_b(x)c_x(n)$, which vanishes, a contradiction. So $x\in T$,
and the second clause of `Q.agree` gives $p.1=p.2.1$.

## The orbital variables

`densityPresentation` takes the presentation `U`, the heights witness $h$
from `U.Heights V w`, and `Denominators` and `Bounds`. It gives
`MovingOrbit.Piece` with these witnesses:

- the orbit `R`, the degree `D` and the chart `Q.chart D`;
- the space `E`, the roots $\Phi$, the Levi space $a$, the Levi data `L`,
  the extremal data `V` and the vectors `w`;
- the homomorphism `U.j`, the factor $p\mapsto$ `U.r p.1`, the factor
  `U.k` and the scalar `U.c`.

The compact set of the chart is `A.W`, nonempty by `A.nonempty`.
`IsRootSet`, `IsLeviSpace`, `Denominators` and `Bounds` are hypotheses.

*Realizes.* Take $b$ in the generic neighbourhoods of the height clause
and of `densityActive`. Pull the almost everywhere clause in $x$ back to
$\pi$ as above. Fix $y$, $p$ and $n$ in the resulting almost everywhere
sets with nonzero pulled back test. By `densityActive`, $p.1\in T$ and
$p.1=p.2.1$, so $p.2=(p.1,p.2.2)$. The vector formula of the heights at
$x=p.1$ and $z=p.2.2$ is then the required formula at `A.e (p.2, c(n))`.
The height family $H=h(n)$ satisfies the positivity, `HeightsUnder` and
norm conditions, since these hold for all $n$.

*Corrects.* For the weight $(b,p,n)\mapsto v_b(r(p.1)j(n))$, take again
$H=h(n)$. Almost everywhere the heights give $v_b(r(x)j(n))=v_b(j(n))$.
For all $n$, $v_b(j(n))$ is the modified weight of $h(n)$ with the root
parameters of `L`.

*The quotient measure.* The map $(y,p,n)\mapsto(y,p.1,n)$ is a product
of identities and the first projection. By `MeasurePreserving.prod` it
carries $dy\otimes(\pi\otimes du)$ to $dy\otimes(\nu\otimes du)$. Composed
with `U.measure` it gives the required measure preserving map to $\sigma$.

*Scalar and test.* Take $b$ in the generic neighbourhoods of
`U.conjugate` and the height clause. Then $\delta(b)=c\cdot$ `R.factor b`.
Pull back the conditions in $x$ to $\pi$. With $x=p.1$ and
$g=r(x)j(n)k(y)$, the test identity of `U.conjugate` at $n^{-1}z_b(x)n$
gives $f\bigl(k(y)\cdot i(n^{-1}z_b(x)n)\bigr)\,\omega(r(x)k(y))$. Here
$\cdot$ denotes `B.conj`. By `U.intertwine` and the conjugacy clause,
$i(n^{-1}z_b(x)n)=j(n)\cdot(r(x)\cdot p_b)$. Since `B.conj` is a right
action (`TwistedSpace.conj_mul`), $k(y)\cdot(j(n)\cdot(r(x)\cdot p_b))$
equals $g\cdot p_b$. As $\omega$ is a homomorphism trivial on $j(n)$
(`U.trivial`), $\omega(g)=\omega(r(x)k(y))$. The last condition of the
heights gives $v_b(g)=v_b(r(x)j(n))$ for every $y$. This holds without
using that the pulled back test is nonzero.
