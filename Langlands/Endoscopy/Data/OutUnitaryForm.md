# The trace form on complex matrices

The declarations live in the namespace `Langlands.Endoscopy.Data.OutKernel`. They support the
compact-group part of the proof of `Langlands.Endoscopy.Data.OutKernelStatement`.

## The unitary group

`unitaryUnits n` is the unitary group $U(n)$ as a subgroup of $\mathrm{GL}_n(\mathbb C)$. Its
carrier is the set of invertible matrices whose underlying matrix lies in Mathlib's
`unitaryGroup (Fin n) ℂ`. `coe_inv_of_mem_unitaryUnits` records $u^{-1} = u^*$.

## The trace form

`traceForm n` is the real bilinear form $B(X, Y) = \operatorname{Re} \operatorname{tr}(X Y^*)$ on
$M_n(\mathbb C)$, viewed as a real vector space. It is proved that:

- $B$ is symmetric (`traceForm_symm`), because $\operatorname{tr}(Y X^*)$ is the complex conjugate of
  $\operatorname{tr}(X Y^*)$;
- $B(X, X) = \sum_{i,j} |X_{ij}|^2$ (`traceForm_self`), so $B$ is positive definite
  (`traceForm_pos`, `eq_zero_of_traceForm_self`);
- for skew-Hermitian $Z$, the map $X \mapsto ZX - XZ$ is skew-adjoint for $B$
  (`traceForm_commutator_skew`), by cyclicity of the trace.

`conjTranspose_eq_neg_of_mem_lieAlgebra` shows that the Lie algebra (`lieAlgebra H`, from
`Langlands.Geometry.Manifold.LinearLieGroup`) of a subgroup $H \le U(n)$ consists of skew-Hermitian
matrices. For $X$ in it, $\exp(tX)$ is unitary for all real $t$, so
$\exp(tX^*) = \exp(tX)^* = \exp(tX)^{-1} = \exp(-tX)$. Differentiating at $t = 0$ gives $X^* = -X$.

`isInvariantPositiveForm_traceForm` packages these facts as
`IsInvariantPositiveForm (unitaryUnits n) (traceForm n)`. This is the structure that the Library's
compact maximal torus theory (`Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus`)
asks for: a symmetric positive definite form, invariant under conjugation by the group, with the
adjoint action of the Lie algebra skew. Invariance is
$\operatorname{tr}(uXu^* \, (uYu^*)^*) = \operatorname{tr}(u X Y^* u^*) = \operatorname{tr}(X Y^*)$.

## Solvable Lie algebras of skew-Hermitian matrices

Let $\mathfrak m$ be a real Lie subalgebra of $M_n(\mathbb C)$ that consists of skew-Hermitian
matrices.

- `lie_eq_zero_of_lie_lie_eq_zero`: if $[a,[a,x]] = 0$ then $[a,x] = 0$. Indeed
  $B([a,x],[a,x]) = -B(x,[a,[a,x]]) = 0$.
- `eq_zero_of_mem_derived_of_central`: a central element $a$ of the derived algebra
  $[\mathfrak m, \mathfrak m]$ is zero. It is $B$-orthogonal to every bracket
  $[x,y]$, because $B(a,[x,y]) = -B([x,a],y) = 0$. Hence it is orthogonal to their span, which
  contains $a$.
- `commute_of_isSolvable`: if $\mathfrak m$ is solvable, then any two of its elements commute.
  Let $D_j$ be the derived series. If $D_{j+2} = 0$, then every $a \in D_{j+1}$ satisfies
  $[a,[a,x]] \in D_{j+2} = 0$, so $a$ is central by the first item. It also lies in $D_1$, so it is
  zero by the second item. Descending induction from $D_k = 0$ gives $D_1 = 0$, so
  $XY - YX = [X,Y] = 0$.

These are the standard facts that the Lie algebra of a compact linear group is reductive and that
its solvable subalgebras are abelian. The proofs here use only the trace form.
