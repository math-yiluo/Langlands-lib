# Semisimple groups with simple Lie algebra are almost simple

Let \(G\) be a group scheme over a field \(k\) whose structure map is affine
and locally of finite type, and let \(\mathfrak g\) be its tangent Lie algebra
`Additive (lieKernel G k)` with the Library's bracket (the instances of
`Langlands.GroupScheme.Lie.FieldAlgebraLie`).

## Statement

`SimpleLieAlgebraAlmostSimpleStatement`: if \(G\) is semisimple
(`IsSemisimple G`) and \(\mathfrak g\) is a simple Lie algebra over \(k\)
(`LieAlgebra.IsSimple k`), then \(G\) is almost simple (`IsAlmostSimple G`):
it is semisimple and noncommutative, and every smooth connected closed normal
subgroup is trivial or equal to \(G\). The theorem
`simpleLieAlgebraAlmostSimple` proves it. No hypothesis on the characteristic
is made; in positive characteristic the hypothesis that \(\mathfrak g\) is
simple is restrictive.

## Proof

*Noncommutativity.* By `IsSemisimple.noncommutative_of_nontrivial` it suffices
to show that \(G\) is not the trivial group. If it were, every tangent vector
would be zero (`RelativeRoot.tangentSubmodule_bot`), and \(\mathfrak g\) would
be abelian, which a simple Lie algebra is not.

*Normal subgroups.* Let \(i\colon H\to G\) be a smooth connected closed normal
subgroup. Its tangent space, the range of the differential of \(i\), is an
ideal of \(\mathfrak g\) by `SubgroupFunctor.lie_lie_mem_of_isNormal`. Since
\(\mathfrak g\) is simple, this ideal is zero or everything. If it is zero,
the connected group \(H\) is trivial by
`RelativeRoot.eq_bot_of_isRepresentedBy_of_tangentSubmodule_eq_bot`. If it is
everything, the smooth closed subgroup \(H\) of the smooth connected group
\(G\) is all of \(G\) by
`RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top`.

## Origin

The notion of almost-simple group is that of J. S. Milne, *Algebraic Groups*
(2017), Definition 19.7 (PDF p. 415), in the form used by the Library's
`IsAlmostSimple`, which quantifies over smooth connected closed normal
subgroups. The statement is the easy direction of the correspondence between
normal subgroups and ideals; the Library uses it to deduce almost-simplicity
from Lie-algebraic information.
