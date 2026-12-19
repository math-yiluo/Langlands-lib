# Scalar levels and discrete vectors

`FiniteScalarDecomposition N R U Z` abstracts a group decomposition suggested
by determinant-power blocks. The intended subgroups are the power subgroup
$N$, the rational scalar lifts $R$, a small scalar subgroup $U$ and the
coefficient group $Z$. In the definition $R$ and $U$ are each abelian, both
centralize $N$, and their commutators with the whole group lie in $Z$.
Every element has the form $d_i r u a$ with $r\in R$, $u\in U$, $a\in N$
and $d_i$ ranging over finitely many elements centralizing $N$.
`HasSmallScalarLevels` asks for such a subgroup $U$ inside each neighborhood
of the identity with the other three subgroups fixed. These are internal
criteria for applying `HasFiniteCyclicCoefficients.of_finite_translates`.

## The centralizer and the coefficient space

Suppose $Z$ is finite. On the centralizer of $U$ the label consisting of
$i$ and the commutators $[r,d_j]$ takes only finitely many values. Choose
one rational factor $s$ for each realized label. Then $s^{-1}r$ commutes
with every $d_j$, with $R$ and with $N$. It also commutes with $U$ because
both $d_i r$ and $d_i s$ do. Thus it is central. The lemma `centralizer`
replaces the representatives by $d_i s$ so the remaining rational factors
are central.

For a unitary action, let $v$ be fixed by $U$ and the central elements of
$R$. Assume each nonidentity element of $Z$ acts on $v$ by a scalar different
from one. Every bounded commuting operator $A$ preserves these conditions.
If $g$ does not centralize $U$, choose $u\in U$ with nontrivial commutator.
Applying $u$ and then comparing with the action of $[u,g]$ forces
$\langle\rho(g)v,A v\rangle$ to vanish. On the centralizer, only the new
representatives and $N$ matter. Hence `finiteCoefficients` passes finite
coefficient dimension from $N$ to the full group.

## Removing the fixed-vector condition

`HasSmallScalarLevels.mem_discretePart` assumes also that $Z$ is central,
the representation space is complete and the orbit map of $v$ is continuous
at the identity. It requires the same rational and coefficient conditions
and finite cyclic coefficient dimension on $N$. For small $U$ the orbit
lies in a small ball about $v$. Its closed convex hull contains a
minimum-norm point, fixed by $U$ by the inner product characterization of
the minimum. Orthogonal projection onto the fixed space therefore
approximates $v$. The projection commutes with $N$ and the center, so its
image satisfies the same scalar conditions and retains finite coefficient
dimension on $N$ by `HasFiniteCyclicCoefficients.map`. The level argument
and `HasFiniteCyclicCoefficients.mem_discretePart` put these approximants
in the discrete part, which is closed.
