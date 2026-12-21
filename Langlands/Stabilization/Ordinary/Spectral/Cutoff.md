# Separation on a Hermitian strip

`Multiplier.separate_of_estimate` gives the analytic separation argument of
Arthur, *A stable trace formula III*, §4, pp. 48–50 and 60–61, for a finite
isometry group and affine Levi parameters. It treats the invariant and stable
integrals in the same way. The index of a Levi integral can include an
endoscopic datum and its scalar weight can be included in the density.

## Inputs and conclusion

Write $L_f$ for `laplace`, the positive-exponent transform on a Euclidean
space $V$. Let $W$ be a finite group acting on a set $X$ of parameters.
The isometries $\rho_w$ of $V$ respect multiplication and the injective
family $\ell:X\to\operatorname{Hom}_{\mathbb R}(V,\mathbb C)$ satisfies
$\ell(wx)(\rho_w v)=\ell(x)(v)$. Suppose $\|\Re\ell(x)\|\le r$ and
$-\overline{\ell(x)}$ belongs to the orbit of $\ell(x)$ for every $x$.
Let $s:\Omega\to X$ pick one representative of each orbit without repetition.
Write $t(x)=\|\Im\ell(x)\|$.

For $R>0$ use finite sets $A(R)\subseteq\Omega$ and $B(R)\subseteq J$.
The first must contain every $i$ with $c_i\ne 0$ and $t(s(i))\le R$.
For each $j\in J$, take an integrable density $D_j$ on a real normed space
$Y$ with Borel measure $\mu$ vanishing on singletons. `AffineChart` requires
that $s(q_j(y))$, for $q_j:Y\to\Omega$, have some orbit translate with
functional $z_j+\mathrm{twist}(u_j y)$, for a fixed $z_j$ and a linear
isometry $u_j:Y\to V$. The translating element may depend on $y$.

`BoundedTest` means an invariant smooth function supported in the closed
ball about zero of radius $N$. Assume that for $R,N,U>0$, every such $f$
with $|L_f(\ell(x))|\le U$ for all $t(x)\ge R$ satisfies
$$
\left|\sum_{i\in A(R)} c_i L_f(\ell(s(i))) -
 \sum_{j\in B(R)}\int_Y D_j(y)L_f(\ell(s(q_j(y))))\,d\mu(y)\right|
 \le C e^{kN} U
$$
with fixed $C$ and $k>0$. Then **every $c_i$ is zero**. This is the
truncation estimate on p. 49 after inserting the discrete and Levi
expansions. Its validity for the trace formula, the strip bound of Lemma 4.1,
and the representations by densities of Lemma 4.3 are external inputs.

## Proof

`BoundedTest.convolution` adds the radii by the support inclusion for
convolution and the triangle inequality. Isometric substitution in the
integral gives invariance. Induction and `laplace_convolution` now give
`BoundedTest.powers` for positive exponents.

`AffineChart.finite` uses injectivity of `twist` and of $u_j$ to put a
fibre of $q_j$ inside the preimage of a finite orbit under an injection.
`AffineChart.schwartz` applies `laplace_restrict` and isometric substitution.
Thus the transformed integrand factor is measurable without any choice of
measurable orbit representatives. `im_norm_smul` proves $t$ invariant by
bounding the operator norm in both directions.

Fix a target orbit and choose the invariant peak $f$ of `exists_laplace_peak`.
Enclose its support in a ball of positive radius $N$. On representatives the
transform equals one at the target and has norm strictly less than one
elsewhere. `laplace_tail` gives uniform decay. Apply `Multiplier.separate`
with $b=kN$, using the estimate on the $m$-fold convolution of radius $mN$.
Orbit invariance extends the tail bound on representatives to all $x$.
The fixed cutoff in `separate` gives an error tending to zero, the discrete
sum tends to the selected coefficient, and the integral terms vanish by
dominated convergence since each target fibre is null.
