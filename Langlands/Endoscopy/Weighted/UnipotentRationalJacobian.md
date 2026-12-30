# The Jacobian of the radical displacement in polynomial coordinates

The module `Langlands.Endoscopy.Weighted.UnipotentRationalJacobian` computes the
push-forward of a Haar measure of $U(F)$ under the displacement
$b\mapsto\operatorname{Ad}(u(b)^{-1})Z-Z$, where $U$ represents the dynamic unipotent subgroup
$U_G(\nu)$, up to one input: a volume identity that ties the normalization of the Haar measure
of $U(F)$ to the normalization of the Haar measure of the Lie algebra $\mathfrak u$ of
$U_G(\nu)$. It is the change of variables from (7) to (8) in J.-L. Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §5.3,
p. 1790, in coordinates over the field $F$.

## The radical chart

Let $G$ be an affine group over a field $F$, $\nu\colon\mathbb G_m\to G$ a cocharacter,
$u\colon U\to G$ a representative of $U_G(\nu)$, and $y=(y_1,\dots,y_n)$ elements of the
coordinate algebra of $U_G(\nu)$ such that $\operatorname{aeval} y$ is an isomorphism from the
polynomial algebra in $n$ variables. `radicalChart ν u hu hy` sends $b\in U(F)$ to the vector of
$\mathfrak u$ (`RationalDisplacement.radical ν`) whose linear coordinates attached to $y$
(`RationalCoordinates.unipotentLieEquiv`) are the $y$-coordinates of $u(b)$
(`RationalCoordinates.pointEquiv`). It is the composite of the coordinate bijection
$U(F)\cong F^n$ with the linear isomorphism $\ell\colon F^n\cong\mathfrak u$.

## The theorem

`lintegral_displacement_eq` takes $F$ a nonarchimedean local field, $G$ smooth, affine and
connected reductive (`IsConnectedReductive`), $l\colon L\to G$ a representative of the
centralizer $Z_G(\nu)$, $u\colon U\to G$ a representative of $U_G(\nu)$, a vector $z$ of the
Lie algebra of $L$ such that the scheme centralizer of $l(z)$ is represented by a maximal torus
of $G$, and $m\in L(F)$. Put $Z=l(\operatorname{Ad}(m^{-1})z)$. Give $U(F)$ the topology
`rationalPointTopology` and its Borel structure. In this local-field setting the coordinate
bijection $U(F)\to F^n$ is a homeomorphism. Indeed, $F$ is a topological ring, so
`subgroupCoordinates` gives a homeomorphism onto the subgroup of $G(F)$, which
`rationalPointSubgroupHomeomorph` identifies with $U(F)$.

Let $du$ be a Haar measure on $U(F)$ with
$du(K)=1$ and $dN$ an additive Haar measure on $\mathfrak u$ such that, for some homogeneous
polynomial coordinates $y$ of positive degrees $d_j$ for the grading by $\nu$ (`GradedLine.homog`
of `isGrading_unipCoaction`), the chart image `radicalChart ν u hu hy '' K` has $dN$-measure
one. Then for every measurable $\varphi\colon\operatorname{Lie}(G)(F)\to[0,\infty]$
$$\int_{U(F)}\varphi\bigl(\operatorname{Ad}(u(b)^{-1})Z-Z\bigr)\,du
 =\frac{\Delta^L(z)^{1/2}}{\Delta^G(l(z))^{1/2}}\int_{\mathfrak u}\varphi(n)\,dN,$$
with the square roots given by `lieDiscriminantFactor`.

## Proof

Let $E\colon F^n\cong U(F)$ be the coordinate homeomorphism (`subgroupCoordinates` followed by
the inverse of `rationalPointSubgroupHomeomorph`) and $\ell$ the continuous linear equivalence
of `unipotentLieEquiv` (`continuousEquivOfSubmodule`). The displacement $N(b)$ lies in
$\mathfrak u$ (`smul_sub_mem_radical`), and $\ell^{-1}(N(b))$ is the commutator vector of the
point $u(b)$ (`unipotentLieEquiv_symm_smul_sub`), a continuous function of the coordinates
(`continuous_commVector`); hence $N$ is continuous and measurable. The chart image of $K$ is
$\ell(E^{-1}(K))$.

The theorem `UnipotentPushforward.lintegral_comp_eq_of_chart`, with the proof
`unipotentBijection` of its bijection hypothesis, is applied to the filtration
$W_i=\{w\in F^n : w_j=0 \text{ whenever } d_j\le i\}$ (`coordFiltration`) with
$r=\max_j d_j$: $W_0=F^n$ because every degree is positive, $W_r=0$, and $W$ is decreasing.
Its hypotheses are:

- left translation is unipotent triangular in the coordinates:
  `symm_mul_apply_add_of_mulEquiv`;
- the linear map $A=\operatorname{ad}Z$ restricted to $\mathfrak u$ preserves the
  filtration in the coordinates $\ell$: `unipotentLieEquiv_symm_ad_eq_zero`;
- $N$ is triangular with linear part $A$: `commVector_add`;
- $\det A\ne0$ and $|\det A|^{-1}=\Delta^L(z)^{1/2}/\Delta^G(l(z))^{1/2}$:
  `RadicalDeterminant.ofReal_inv_det_smul_eq` applied to $m^{-1}$, using the maximal torus
  hypothesis on the centralizer of $l(z)$.

The normalizing sets correspond because $E^{-1}(K)=\ell^{-1}(\ell(E^{-1}(K)))$, and the theorem
gives the identity with the factor $|\det A|^{-1}$, which is the stated ratio.
