# Descent of the semisimple representative

`rationalTorusFibre` proves `RationalTorusFibreStatement`. The motivation
is the identity semisimple class in the formula for elliptic coefficients
in James Arthur, *A stable trace formula I. General expansions*, §2,
pp. 27–30. The proof uses descent for closed subgroups.

## Detecting the torus

Let $e:H\to A$ be a closed subgroup over a field $k$ and let $L/k$ be a
field extension. The map on rational points is injective since $e$ is a
monomorphism. If $x\in A(k)$ belongs to the subgroup after scalar
extension, `reflect_range` first identifies scalar extension on points
with pullback along $\operatorname{Spec} L\to\operatorname{Spec} k$.
The range of $e$ as a subgroup functor commutes with base change.
The field extension is faithfully flat and quasi-compact, so the pullback
map on the source schemes is an effective epimorphism.
`SubgroupFunctor.mem_range_of_comp_mem_range` descends the factorization
of $x$ through $e$.

For `GlobalCentralTorus.rationalAt_mem_range_iff` choose one place of
$S$ and carry a local lift back through the given isomorphism from the
base change of the torus to the local model. The commuting square of
embeddings, followed by cancellation of the component isomorphism,
puts the scalar extension of the rational point in the required range.
The preceding descent applies. Conversely
`GlobalCentralTorus.embedAt_rationalAt` gives the tuple of images of the
rational lift. Injectivity of each local embedding proves that every lift
of the tuple equals this one, which is the content of
`GlobalCentralTorus.rationalAt_lift`. Its hypotheses name no semisimple
class: it applies to any tuple of local points of $Z$ over a nonempty $S$
whose images are the localizations of $s$.

## Passing to the class

`GlobalCentralTorus.isIdentityClass_iff_mem_range` recognizes the identity
class on the given representative. The range equivalence and injectivity
give the unique rational lift. Its image $s$ is central. A stabilizing
translation $a$ must therefore satisfy $e_i(a)s=g^{-1}sg=s$.
Cancel $s$ and use injectivity of $e_i$ to get $a=1$.
