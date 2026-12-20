# Exponential coordinates on a unipotent group in characteristic zero

Let $F$ be a Hausdorff topological field of characteristic zero and $U$ an affine unipotent
group scheme of finite type over $F$. Give the rational points $U(F)$ the topology
`rationalPointTopology F U.X` and write $\mathfrak u$ for the Lie algebra
`Additive (lieKernel U F)`. `Unipotent.exists_expCoordinates` gives $d\in\mathbb N$, a linear
equivalence $e:\mathfrak u\to F^d$ and a homeomorphism $E:F^d\to U(F)$ with

1. $E(0)=1$ and $E(-x)=E(x)^{-1}$;
2. for every endomorphism $a$ of $U$: $a(E(x))=E\bigl(e\,\mathrm{Lie}(a)\,e^{-1}x\bigr)$,
   where $\mathrm{Lie}(a)$ = `Lie.targetMapLinear a F`;
3. for every automorphism $\alpha$ of $U$ there are $N$ and a decreasing chain of subspaces
   $F^d=W_0\supseteq W_1\supseteq\dots\supseteq W_N=0$, each mapped onto itself by
   $e\,\mathrm{Lie}(\alpha)\,e^{-1}$, such that for $s,t\in W_k$ and all $a,b$
   $$E^{-1}(E(a+s)E(b+t))-E^{-1}(E(a)E(b))-(s+t)\in W_{k+1}.$$

So $E$ is the exponential map read in linear coordinates: it linearizes every endomorphism,
and the group law is the identity on each graded piece of an $\alpha$-stable flag.

## Construction

`Algebra.GradedHopf.exists_unitriangular_matrixCoefficients` provides a unitriangular matrix
of Hopf coefficients of $U$, i.e. `K : UnitriangularCoefficients F A n` with $A$ the
coordinate Hopf algebra. The general statement is then
`UnitriangularCoefficients.exists_expCoordinates` for such `K`. Write
$\Phi(g)\in M_n(F)$ for the matrix of $g\in U(F)$ under `K.rep` (see `SchemeUnitriangular`)
and $\mathfrak u_K$ = `K.equations.lie` for the tangent space of the matrix equations.

* `expPoint w` is the rational point with $\Phi=\exp w$ for $w\in\mathfrak u_K$ (it exists by
  `uexp_mem_points` and `exists_rationalMatrix_rep_eq`), and `logPoint g` $=\log\Phi(g)$
  (in $\mathfrak u_K$ by `ulog_mem_lie`). They are inverse (`expEquiv`) by `ulog_uexp`,
  `uexp_ulog` and injectivity of $\Phi$. Similarly `expPoint_zero`, `expPoint_neg`
  (from `uexp_neg_mul_uexp`), and `logPoint_mul`: the product in these coordinates is
  `logMul`.
* $e$ is `K.lieEquiv` followed by the coordinates of a basis of $\mathfrak u_K$, and
  $E(x)$ = `expPoint` of the corresponding vector.
* Continuity. $\Phi$ is a topological embedding (`isEmbedding_rationalMatrix`): `K.rep` is a
  closed subgroup and $\Phi(g)$ is upper unitriangular, so has determinant $1$, and
  `MatrixRepresentation.isEmbedding_rationalMatrix_val` applies. So $E$ is continuous because
  $\Phi\circ E$ is $\exp$ (a polynomial map, `continuous_uexp`) composed with a linear map
  from $F^d$ (`LinearMap.continuous_on_pi`). $E^{-1}$ is a linear map composed with
  $\log\circ\Phi$: a linear left inverse of $\mathfrak u_K\hookrightarrow M_n(F)$ extends the
  coordinate map to all matrices, and linear maps out of $M_n(F)$ are continuous
  (`continuous_linearMap_matrix`).
* Item 2: by `rationalMatrix_rep_map` and `polyMap_uexp`,
  $\Phi(a(\exp w))=\exp(d(\texttt{K.endo}\ a)\,w)$ (`map_expPoint`), and
  `lieEquiv_targetMapLinear` (from `kernelDifferential_rep_targetMapLinear`) identifies
  $d(\texttt{K.endo}\ a)$ with $\mathrm{Lie}(a)$ under `K.lieEquiv`.
* Item 3: let $\varphi$ = `K.endo α.hom`. The polynomial endomorphism of $\alpha^{-1}$ inverts
  $\varphi$ on rational solutions (`polyMap_endo_inv`), so $d\varphi$ is injective on
  $\mathfrak u_K$ (`diffLie_injective_of_inverse`). Take $N=n$ and $W_k$ the image of
  `φ.flag k` in the coordinates. The flag properties and `map_diffLie_flag` give the chain
  conditions and the stability, and `logMul_perturb_mem_flag` gives the congruence for the
  group law.
