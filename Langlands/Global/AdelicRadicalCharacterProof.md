# Contraction of the adelic radical

`Langlands.Global.AdelicGroupPoints.adelicRadicalCharacter` proves
`AdelicRadicalCharacterStatement`. This is a consequence of the dynamic
description of a parabolic and the topology of adelic points. It explains why
twisting by a continuous character preserves left invariance under the
unipotent radical.

## Approaching zero by units

Write $A=\mathbb A_F$ for the adele **ring**. Every neighbourhood of zero
contains a product $U\times V$ of neighbourhoods of zero in the infinite and
finite adeles. The real scalar map into the infinite adeles is continuous at
each place, so some positive real number gives a unit in $U$. By
`exists_finiteLattice_subset`, $V$ contains a lattice
$L_m=\prod_v\pi_v^{-m(v)}\mathcal O_v$ with $m$ finitely supported. The
corresponding fractional ideal `Hecke.latticeIdeal m` contains a nonzero
integer of $F$. Its diagonal finite adele belongs to $L_m$ by
`Hecke.mem_latticeIdeal_iff_forall_mem` and has the diagonal inverse. The two
units together belong to $U\times V$. Thus $0\in\overline{A^\times}$.

## Evaluating an extended orbit

For a cocharacter $\lambda$, suppose that the orbit of $g\in G(A)$ extends to
a map $e\colon\operatorname{Spec} A\times_F\mathbb A^1_F\to G$ with value
$1$ at zero. Let $v(x)$ be the value of $e$ along the section with coordinate
$x\in A$. The lemma `specialize` identifies this section with the composite
of the spectrum map of evaluation $A[X]\to A$ and `AffineLine.polynomialPoint`.
Consequently, for every regular function $a$ on $G$, its value at $v(x)$ is
the evaluation at $x$ of the polynomial obtained by pulling $a$ back along
`polynomialPoint` followed by $e$. Polynomial evaluation is continuous over
the topological ring $A$, so `continuous_affinePoints_iff` gives continuity of
$v$.

For $x\in A^\times$ the section factors through the multiplicative group.
The orbit extension identity gives $v(x)=\lambda(x)g\lambda(x)^{-1}$.
A continuous circle character $\omega$ takes the same value on conjugates,
so the closed set $\{x\mid\omega(v(x))=\omega(g)\}$ contains all units.
It contains zero, whence $\omega(g)=\omega(1)=1$.

## The parabolic quotient subgroup

`parabolicDynamic` supplies a defining cocharacter for the given parabolic.
`radical_range_eq_dynamic_unipotent` supplies exactly the extension with
value one for every point in the image of the specified geometric radical.
This proves the first assertion without a rational triviality hypothesis.
If $\omega$ also kills $G(F)$, then `rational_naturality` puts the image of
$M(F)$ in its kernel for any map $M\to P$. Taking the join of the two
subgroups gives the asserted kernel inclusion.
