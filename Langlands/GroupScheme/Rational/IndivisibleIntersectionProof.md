# The extra double-root point in a unitary group

`Langlands.GroupScheme.indivisibleIntersectionCounterexample` proves
[IndivisibleIntersectionCounterexampleStatement](IndivisibleIntersectionStatement.md).
The intersection assertion in Renard, *Représentations des groupes réductifs
p-adiques* (French version of 9 July 2026), V.4.2(ii), p. 118, fails when
closure is tested among the indivisible roots of V.3.4 and V.3.12, pp. 110
and 112. The full-root version is the correction supplied by the outer
equality of Borel–Tits, *Groupes réductifs* (1965), §3.22(c), p. 83,
with closure as in §3.8, pp. 76–77. The linked statement explains the
source conventions and the use of reduced test schemes.

## The two subsets

Take a separable quadratic extension $L/k$. Use the connected reductive
special unitary group of two hyperbolic planes and a line of norm one.
[SU5SplitTorus](../Examples/SU5SplitTorus.md) constructs a maximal split
torus by acting on the planes with reciprocal scalars. The five weights
after splitting are $e_1,e_2,0,-e_1,-e_2$. Their nonzero differences form
the full relative root set $BC_2$ by
[SU5RelativeRoots](../Examples/SU5RelativeRoots.md).

Set

$$ S=\{e_1\},\qquad X=\{e_1-e_2,e_2+e_1\}. $$

[SU5RootSubsets](../Examples/SU5RootSubsets.md) proves disjointness,
genericity of $(2,1)$, closure of $S$ and unipotence of $X$ among the
indivisible roots. The lemmas `SU5.not_closed_S` and `SU5.not_closed_X`
locate the failure of the corrected hypotheses. Both sets omit $2e_1$,
which occurs as $e_1+e_1$ and as $(e_1-e_2)+(e_2+e_1)$. This is a full
relative root and is divisible by two.

## A reduced test and the generated subgroups

Use $\operatorname{Spec} L$ as a reduced test scheme over $k$. In the
split special linear group write $u_{ij}=I+E_{ij}$ with indices numbered
from one in the displayed weight order. By
[SpecialLinearRootCommutator](../SpecialLinearRootCommutator.md),

$$ u_{12} u_{24} u_{12}^{-1} u_{24}^{-1}=u_{14}\ne I. $$

`SU5.commutator_over` uses the inverse splitting isomorphism and the
base change equivalence on points. They preserve products, inverses and
nonidentity. `SU5.unsplit_mem_subgroup` transports the three root-subgroup
memberships to the relative roots $e_1-e_2$, $e_2+e_1$, and $2e_1$.
`SU5.exists_commutator` specializes to the field test, whose global sections
are nontrivial.

`SU5.exists_reduced_witness` works for any choices of the three groups
satisfying the prescribed generation predicates. The first two points lie
in $U(X)$, hence so does their commutator. The inclusion
$U_{2e_1}\subseteq U_{e_1}$ from
[RootSubgroupMultipleInclusion](RootSubgroupMultipleInclusion.md) puts
that commutator in $G(S)$ as well. Since $S\cap X=\varnothing$, the
closed identity subgroup is an admissible comparison in the minimality
property of $U(S\cap X)$. Its range contains only the identity, excluding
the commutator. Thus the forward implication of the reduced-point equality
fails.

`SU5.refute` invokes [rootSubsetGroupExistence](RootSubsetGroupExistenceProof.md)
to obtain actual closed subgroups for all three sets. The argument applies
over every separable quadratic extension. For an unconditional example in
each universe, the proof takes a universe lift of $\mathbb Q_3$ and its
unramified extension of degree two from
[unramifiedExtensionDegreeExistence](../../ClassFieldTheory/Local/UnramifiedExtensionDegreeProof.md).
The full-root conjunct follows directly by applying
[unipotentRootSubsetGroupIntersection](UnipotentRootSubsetGroupIntersectionProof.md).
