# Proof of the proper linear realization of a twist from a matrix recurrence

`Langlands.Endoscopy.Weighted.Unramified.twistLinearization` proves
[`TwistLinearizationStatement`](TwistLinearization.md). Let $F$ be a
characteristic-zero nonarchimedean local field, $G$ a topological group,
$\sigma$ a continuous group automorphism of $G$ and
$\rho:G\to\mathrm{GL}_n(F)$ a homomorphism that is a closed embedding. Let
$q=\sum_i q_iX^i$ be a monic separable polynomial with $q(1)=0$ and
$$
  \sum_i q_i\,\rho(\sigma^i(g))=0\qquad(g\in G).
$$
Then there are $m>0$, a homomorphism $\tau:G\to\mathrm{GL}_m(F)$ and
$S\in\mathrm{GL}_m(F)$ with $\tau(\sigma(g))=S\tau(g)S^{-1}$, such that left
multiplication by $S$ on $M_m(F)$ is semisimple and $g\mapsto\tau(g)$ is a
proper map into $M_m(F)$.

The theorem is deduced from
`Langlands.Endoscopy.Weighted.Unramified.TwistLinearization.exists_realization`,
which proves the same conclusion for any field $F$ with a Hausdorff topology
making it a topological ring. A nonarchimedean local field is such a field.
The hypotheses `CharZero F`, $q(0)\neq0$ and the continuity of the group
operations of $G$ are not used.

## The segment algebra

Write $d=\deg q$; $d>0$ because $q$ is monic and $q(1)=0$
(`Polynomial.Monic.natDegree_pos`). Let
$$
  A=M_n(F)\times M_n(F)\times F,\qquad B=A^{d}
$$
(`Coeff`, `Ambient`), finite-dimensional $F$-algebras with componentwise
operations. The map
$$
  \psi(g)=\bigl(\rho(g),\ (\rho(g)^{-1})^{\mathsf T},\ 1\bigr)
$$
is a homomorphism $G\to A$ (`coeffHom`): the transposed inverse is
multiplicative since $((xy)^{-1})^{\mathsf T}=(x^{-1})^{\mathsf T}(y^{-1})^{\mathsf T}$.
So is
$$
  \varphi(g)=\bigl(\psi(\sigma^j(g))\bigr)_{0\le j<d}\in B
$$
(`seqHom`). Let $V\subseteq B$ be the $F$-span of $\varphi(G)$ (`seqSpan`).
Since $\varphi(h)\varphi(g)=\varphi(hg)$, left multiplication by $\varphi(h)$
preserves $V$ (`seqHom_mul_mem`). This gives a homomorphism
$L:G\to\operatorname{End}_F(V)$ (`leftHom`).

## The recurrence and the shift

All three coordinates of $\psi$ satisfy the recurrence
(`sum_coeff_smul_coeffHom`):
$$
  \sum_{i=0}^{d}q_i\,\psi(\sigma^i(g))=0 .
$$
For the first coordinate this is the hypothesis, after replacing the sum over
the support of $q$ by the sum over $0\le i\le d$. For the second it is the
transpose of the hypothesis at $g^{-1}$, using
$\rho(\sigma^i(g^{-1}))=\rho(\sigma^i(g))^{-1}$. For the third it is
$\sum_iq_i=q(1)=0$.

The companion shift $T':B\to B$ (`shift`) is the linear map
$$
  T'(x)_j=x_{j+1}\ (j+1<d),\qquad
  T'(x)_{d-1}=-\sum_{i<d}q_i\,x_i .
$$
Since $q_d=1$, the recurrence gives $T'(\varphi(g))=\varphi(\sigma(g))$
(`shift_seqHom`). Hence $T'$ preserves $V$ (`shift_mem`). Let $T$ be its
restriction to $V$ (`shiftRestrict`). Evaluating on the spanning vectors
$\varphi(g)$ gives:

- $T\circ L(h)=L(\sigma(h))\circ T$, because both send $\varphi(g)$ to
  $\varphi(\sigma(hg))$ (`shiftRestrict_mul_leftHom`);
- $T$ is surjective, because $\varphi(g)=T(\varphi(\sigma^{-1}(g)))$
  (`shiftRestrict_surjective`). As $V$ is finite-dimensional, $T$ is
  bijective and hence a unit of $\operatorname{End}_F(V)$;
- $q(T)=0$, because $T^i\varphi(g)=\varphi(\sigma^i(g))$
  (`shiftRestrict_pow_apply`) and the $j$-th coordinate of
  $\sum_iq_i\varphi(\sigma^i(g))$ is the recurrence at $\sigma^j(g)$
  (`aeval_shiftRestrict`).

## The matrices

Let $m=\dim_FV$ and fix a basis of $V$ (`Module.finBasis`). Let
$e:\operatorname{End}_F(V)\to M_m(F)$ be the matrix algebra isomorphism
`LinearMap.toMatrixAlgEquiv`. Put $\tau(g)=e(L(g))$, a unit because $G$ is a
group (`MonoidHom.toHomUnits`), and $S=e(T)$.

- **Positivity.** $\varphi(1)=1\in V$ is nonzero, since its last coordinate
  at $j=0$ is $1$. So $m>0$.
- **Conjugation.** Applying $e$ to $T\,L(g)=L(\sigma(g))\,T$ gives
  $\tau(\sigma(g))S=S\tau(g)$.
- **Semisimplicity.** $q(S)=e(q(T))=0$. Since $\ell_S$, left multiplication
  by $S$ on $M_m(F)$, is the image of $S$ under the algebra homomorphism
  `Algebra.lmul`, also $q(\ell_S)=0$. A separable polynomial is squarefree,
  so $\ell_S$ is semisimple by
  `Module.End.isSemisimple_of_squarefree_aeval_eq_zero`.

## Continuity

The space $B$ has the product topology. It is the module topology:
`IsModuleTopology` holds for $F$, for finite products and for $M_n(F)$, the
last as the function type $\mathrm{Fin}\,n\to\mathrm{Fin}\,n\to F$. So every
$F$-linear map $B\to F$ is continuous
(`IsModuleTopology.continuous_of_linearMap`). The map $\varphi$ is continuous
because $\rho$, the inverse in $\mathrm{GL}_n(F)$, the transpose and the
iterates of $\sigma$ are. For the entry $(i,k)$ of $\tau(g)$, extend the
$i$-th coordinate function of the basis to a linear form $\ell_i$ on $B$
(`LinearMap.exists_extend`). Then
$$
  \tau(g)_{ik}=\ell_i\bigl(\varphi(g)\,b_k\bigr),
$$
which is continuous in $g$.

## Properness

Let $c$ be the coordinate vector of $\varphi(1)$ and define
$\Phi:M_m(F)\to M_n(F)\times M_n(F)^{\mathrm{op}}$ as follows. Take the
element of $V$ with coordinate vector $Mc$ and read off its coordinate at
$j=0$, a triple $(a,b',t)$. Put $\Phi(M)=(a,\ (b'^{\mathsf T})^{\mathrm{op}})$.
The map $\Phi$ is continuous, being built from a linear map out of $F^m$
(`LinearMap.continuous_on_pi`), a coordinate projection and the transpose.
By `LinearMap.toMatrix_mulVec_repr`, $\tau(g)c$ is the coordinate vector of
$L(g)\varphi(1)=\varphi(g)$, whose coordinate at $j=0$ is $\psi(g)$. Hence
$$
  \Phi(\tau(g))=\bigl(\rho(g),\ \rho(g)^{-1}\bigr)=\iota(\rho(g)),
$$
where $\iota:\mathrm{GL}_n(F)\to M_n(F)\times M_n(F)^{\mathrm{op}}$ is the
embedding `Units.embedProduct` that defines the topology of
$\mathrm{GL}_n(F)$. It is a closed embedding
(`Units.isClosedEmbedding_embedProduct`), so $\iota\circ\rho$ is a closed
embedding and hence proper. The maps $g\mapsto\tau(g)$ and $\Phi$ are
continuous, $M_m(F)$ is Hausdorff and $\Phi\circ\tau=\iota\circ\rho$ is
proper. Hence $g\mapsto\tau(g)$ is proper (`isProperMap_of_comp_of_t2`).
