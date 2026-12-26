# Integrality of the generalized Weyl polynomial at one place: proof

This file proves `LocalWeylIntegralityStatement` (module
`Langlands.Stabilization.Geometric.Descent.WeylIntegralityLocal`) as the
theorem `weylIntegrality`. The statement is the local form of the first
conclusion of `DescendantLevelsStatement`: if
$q(g)\,x_L\,q(g)^{-1}\in q(K)$ for the coefficient integral points $K$ of a
reductive model $M$ of $G_L$, then every coefficient of the generalized Weyl
polynomial $\det\bigl((1+X)I-\operatorname{Ad}(x)\bigr)$ of $x\in Q(k)$ lies
in $\mathcal O_L$ after mapping to $L$. Arthur does not state this in
*A stable trace formula II. Global descent formulas*, §1, (1.5), pp. 12–13
(`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`); it is
the intermediate step needed there to apply the admissibility test of the
generalized Weyl polynomial. The argument below is the standard lattice
argument.

## Declarations

| Lean name | Content |
| --- | --- |
| `charpoly_coeff_mem_range_of_isLattice` | If $R$ is a principal ideal domain with fraction field $K$, $V$ a finite-dimensional $K$-vector space, $\Lambda\subseteq V$ an $R$-lattice (`Submodule.IsLattice`) and $f:V\to V$ a $K$-linear map with $f(\Lambda)\subseteq\Lambda$, then every coefficient of the characteristic polynomial of $f$ lies in the image of $R$. |
| `toUnit_comp_eq_sectionsCoeffEquiv` | For a group scheme $X$ over a field $L$ and $y\in X(L)$, the composite of $y$ with the structure morphism of the test object $\operatorname{Spec}L$ equals `AffineWeil.sectionsCoeffEquiv L X y`. |
| `genericLie_map_adjoint` | For a homomorphism $f:G\to Q$ of affine group schemes over $L$, the differential (`GenericLie.map`) intertwines $\operatorname{Ad}(c)$ and $\operatorname{Ad}(f(c))$ for $c\in G(L)$. |
| `isLattice_map_lieLattice` | If $M$ is a smooth integral model of $G$ over $\mathcal O_L$ and $f:G\to Q$ has surjective differential, then the image of the Lie lattice `M.lieLattice` under the differential of $f$ is an $\mathcal O_L$-lattice in the Lie algebra of $Q$. |
| `weylIntegrality` | `LocalWeylIntegralityStatement.{u}`. |

## Proof

**Lattice lemma.** In `charpoly_coeff_mem_range_of_isLattice` the lattice
$\Lambda$ is free over $R$ (`Module.Free.chooseBasis`); its basis $b$ extends
to a $K$-basis $B$ of $V$ (`Module.Basis.extendOfIsLattice`). The coordinates
of a lattice vector in $B$ are the images of its coordinates in $b$, so the
matrix of $f$ in $B$ is the image under $R\to K$ of the matrix of the
restriction $f|_\Lambda$ in $b$. The characteristic polynomial commutes with
this ring map (`Matrix.charpoly_map`), and `LinearMap.charpoly_toMatrix`
identifies it with that of $f$.

**Image lattice.** In `isLattice_map_lieLattice` the Lie lattice of a smooth
model is a lattice (`IntegralModel.lieLattice_isLattice`). Its image is
finitely generated, and its $L$-span is the image of the $L$-span of
`M.lieLattice`, that is of the whole Lie algebra of $G$, under the
differential; this is everything when the differential is surjective.

**Main proof.** Write $G_L$, $Q_L$ for the base changes and $q_L$ for the base
change of $q$. The group $Q_L$ is connected reductive
(`connectedReductiveFieldExtensionStatement`).

1. *Smoothness of $q$.* The kernel of $q$ is the central induced torus $Z$,
   which is connected reductive and hence smooth, so the fppf quotient map $q$
   is smooth (`IsFppfQuotient.smooth_of_smooth_kernel`); smoothness is stable
   under base change (`MorphismProperty.overPullbackMap`), so $q_L$ is smooth and
   its differential is surjective (`Lie.targetMapLinear_surjective_of_smooth`).
2. *Conjugation.* The hypothesis gives $c\in K$ with
   $q(c)=q(g)\,x_L\,q(g)^{-1}$. Transporting through `baseChangeCoeffEquiv`
   (with `baseChangeCoeffEquiv_map` and `baseChangeCoeffEquiv_rationalExtend`)
   gives the same identity for rational points of $Q_L$, and
   `IntegralModel.mem_coefficientIntegralPoints_iff` turns $c\in K$ into
   membership of the corresponding rational point $c'$ of $G_L$ in
   `M.integralPoints`.
3. *Weyl polynomial.* By `weylPolynomial_localize` the Weyl polynomial of the
   image $x_L$ of $x$ in $Q_L$ is the image of that of $x$; by
   `weylPolynomial_conj` it equals the Weyl polynomial of $z=q_L(c')$, which
   is the characteristic polynomial of $\operatorname{Ad}(z)-1$ on the Lie
   algebra of $Q_L$ (unfolding `weylPolynomial` and using
   `toUnit_comp_eq_sectionsCoeffEquiv`).
4. *Integrality.* The reductive model $M$ is smooth, so
   $\Lambda=\mathrm dq_L(\texttt{M.lieLattice})$ is a lattice by
   `isLattice_map_lieLattice`. It is preserved by $\operatorname{Ad}(z)-1$:
   for $Y$ in `M.lieLattice`, `genericLie_map_adjoint` rewrites
   $\operatorname{Ad}(z)\,\mathrm dq_L(Y)$ as
   $\mathrm dq_L(\operatorname{Ad}(c')Y)$, and $\operatorname{Ad}(c')Y$ lies in
   `M.lieLattice` by `IntegralModel.adjoint_mem_lieLattice`. The lattice lemma
   with $R=\mathcal O_L$ then puts every coefficient in $\mathcal O_L$.
