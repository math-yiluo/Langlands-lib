# The exponential on geometric conjugacy classes: proof

The theorem `Langlands.Endoscopy.Weighted.diagramGeometricExp` proves
`DiagramGeometricExpStatement` of the module
`Langlands.Endoscopy.Weighted.DiagramGeometricExp`. Write $\Omega$ for
the separable closure of $F$, with the topology
`LocalGalois.Separable.sepClosureTopology F` of the spectral norm, and
$p$ for the residue characteristic. The auxiliary results are in the
namespace `Langlands.Endoscopy.Weighted.DiagramExp`.

## Matrix pairs

`MatrixPair p A B` is the conjunction of the two limits in
`DiagramExpPair` for a single pair of square matrices over a topological
field:
$$
\sum_{m\ge0}\frac{A^m}{m!}=B,\qquad
\lim_{m\to\infty}p^{-m}\bigl(B^{p^m}-1\bigr)=A .
$$
By `pair_iff`, `DiagramExpPair G X g` says exactly that
$(d\rho(X),\rho(g))$ is a matrix pair for every representation $\rho$.
The following facts are proved for matrices alone.

- `MatrixPair.map`: a continuous ring map $\varphi$ of matrix rings that
  is semilinear over a field map $\psi$ preserves matrix pairs. The
  factorials and the powers of $p$ are natural numbers, so $\psi$ fixes
  them. `MatrixPair.map_entries` applies this to the entrywise map of a
  continuous field map, and `MatrixPair.conj` to conjugation
  $M\mapsto PMP^{-1}$ by an invertible matrix (`conjHom`).
- `MatrixPair.of_map_entries`: if $\psi$ is inducing and the entrywise
  images form a matrix pair, so do the original matrices. Both limits
  are pulled back along the inducing map of matrices.
- `MatrixPair.tendsto_pow`: if $p^m\to0$, multiplying the scaled limit
  by $p^m$ gives $B^{p^m}\to1$. `tendsto_pow_of_map` pulls this
  convergence back along an inducing field map.

## The topology of the separable closure

The norm on $\Omega$ is the spectral norm over $F$ with the norm
`LocalGalois.localNormedField F`, whose topology is the given topology
of $F$. `sep_isTopologicalRing` and `sep_t2Space` record that $\Omega$
is a Hausdorff topological ring. The spectral norm extends the norm of
$F$ (`spectralNorm_extends`), so `sep_isInducing_algebraMap` shows that
$F\to\Omega$ is an isometry, hence inducing. Every
$\sigma\in\operatorname{Aut}(\Omega/F)$ preserves the spectral norm
(`spectralNorm_eq_of_equiv`), so `sep_continuous_galois` shows that
$\sigma$ is continuous.

## Separation over any coefficient algebra

`coefficient_induction` proves a property of all elements of the
coordinate algebra from its truth on all representation coefficients
and closure under sums and scalars. It rests on
`Lie.exists_representation_coefficient_span`. For any commutative
$F$-algebra $A$:

- `point_ext`: two $A$-points with equal matrices in all representations
  coincide. Their coordinate homomorphisms agree on the coefficients by
  `coordinateMatrix_map`.
- `tangent_ext`: two tangent vectors over $A$ with equal differentials
  in all representations coincide. `derivation_entry` identifies the
  identity derivation of a tangent vector on a coefficient with the
  entry of its tangent matrix. The tangent vectors are then compared
  through `Lie.kernelDerivationEquiv`.

## Matrices of the actions

For a representation $\rho$ of $G$:

- `kernelDifferential_adjoint` and `affineMatrix_conj`: the adjoint
  action of $a$ and conjugation by $a$ conjugate the differential and
  the point matrix by $\rho(a)$. The first follows from
  `MatrixRepresentation.tangentMatrix_conjugation`.
- `kernelDifferential_galois` and `affineMatrix_galois`: the Galois
  action of $\sigma$ applies $\sigma$ to the matrix entries, by
  `tangentMatrix_naturality` and `affineMatrix_naturality`.
- `kernelDifferential_extend` and `affineMatrix_twist`: the extension
  `GeometricLie.extend` of a rational vector and the image
  `twistRationalMap F G g` of a rational point have the rational
  matrices mapped entrywise into $\Omega$.
- `kernelDifferential_restrict`: for $i\colon H\to G$, the differential
  of the restriction of $\rho$ at $X$ is the differential of $\rho$ at
  the target vector of $X$. `affineMatrix_restrict` gives the same for
  points.

## The scaled limit for rational pairs

`rational_scaled_limit` proves the scaled limit over $F$ for a rational
pair. Assume that $G$ is connected reductive and satisfies
`WaldspurgerGroupBound F G`, that $X$ is topologically nilpotent and
that $g$ is its rational exponential. Choose $R$ with
$R^{p-1}=\|p\|$ by `LocalExp.exists_radius`. Every root of the
characteristic polynomial of $d\rho(X)$ in the algebraic closure has
norm $<1$ by `norm_root_lt_one`. By `tangent_root_on_torus` it is a root
for a tangent vector of a rational maximal torus. `torus_tangent_bound`
then gives norm $<R$. This lemma takes a finite Galois splitting field
of the torus from `torusFiniteGaloisSplitting` and the lattice bound
`lattice_bound`, and applies `torus_tangent_estimate`; it is the tangent
half of the private lemma `bounds_on_torus` of `LocalExponentialProof`.
These lemmas are in the namespace `LocalExp` of the modules under
`LocalExponential`. `LocalExp.forward_spectral` then gives a sum of the exponential
series whose scaled powers tend to $d\rho(X)$. By uniqueness of sums
this sum is $\rho(g)$.

`tendsto_pow_of_hasSum` shows that a convergent exponential series has
$A^m\to0$, since $A^m=m!\cdot A^m/m!$ and $\|m!\|\le1$ in the
ultrametric field $F$.

## The main proof

**The exponential.** By `point_ext` and uniqueness of sums, a graph pair
determines its point. Take the domain to be the set of vectors $X$
admitting a pair. Set `exp X` to be the chosen point on the domain and
$1$ off it. The graph property follows from this uniqueness. If two
vectors of the domain have the same point, the scaled limits of the
same matrices give equal differentials, so `tangent_ext` gives
injectivity. `MatrixPair.conj` with the formulas for the adjoint action
carries a pair $(X,g)$ to $(a\cdot X,aga^{-1})$. This gives stability
and the conjugation identity. `MatrixPair.map_entries` with
`sep_continuous_galois` carries it to $(\sigma X,\sigma g)$. This gives
invariance and Galois equivariance.

**Functoriality.** For $i\colon H\to G$ and a representation $\rho$ of
$G$, apply the pair hypothesis to the restriction of $\rho$ along $i$.
`kernelDifferential_restrict` and `affineMatrix_restrict` identify its
matrices with those of the image pair.

**Rational pairs.** By `kernelDifferential_extend` and
`affineMatrix_twist`, the geometric condition concerns the rational
matrices mapped into $\Omega$. If it holds, `MatrixPair.of_map_entries`
with `sep_isInducing_algebraMap` gives the pair over $F$. Its sums give
`IsLieExponential G X g`, and `tendsto_pow_of_hasSum` gives
`IsTopNilpotent G X`. Conversely, `IsLieExponential G X g` and
`rational_scaled_limit` give the pair over $F$, and
`MatrixPair.map_entries` carries it to $\Omega$.

**Topological unipotence.** Let $E$ be a `DiagramExponential G`. If the
image of $g$ equals `E.exp Y` for $Y$ in the domain, then $(Y,g)$ is a
graph pair. The powers $p^m$ tend to $0$ in $F$ by
`LocalExp.residue_norm_lt_one`, hence in $\Omega$. So
`MatrixPair.tendsto_pow` and `tendsto_pow_of_map` give
$\rho(g)^{p^m}\to1$ over $F$ in every representation.
`LocalExp.topUnipotent_of_matrix` turns this into topological
unipotence. Conversely, for topologically unipotent $g$ the theorem
`localExponential` gives a topologically nilpotent $X$ with
`IsLieExponential G X g`. The rational case above makes the extension
of $X$ and the image of $g$ a geometric pair. By the graph property of
$E$, the extension lies in the domain of $E$ and is mapped to the image
of $g$.
