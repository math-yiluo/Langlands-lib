# Approximation by compact types on the archimedean source

`Langlands.Endoscopy.Transfer.Archimedean.CompactTypesStatement` supplies a
choice of the dense set in `LimitsStatement`. Take the rational points of an
affine group of finite type over an `RCLike` field with the stated real Lie
group structure. Let $L,R$ be any two compact subgroups. `BiFinite L R f`
means that the functions

$$
x\longmapsto f(l^{-1}xr),\qquad l\in L,\quad r\in R,
$$

span a finite-dimensional complex space. In twisted group coordinates one
can take the image of a compact subgroup under the twisting automorphism on
the right. The subgroups need not be maximal or equal.

On any fixed compact support stage whose compact set is stable under both
subgroups, the tests with this property are dense for uniform convergence
of every Lie derivative word on each compact. In addition the set of all
such tests satisfies `StageDense`. For the latter conclusion each test can
use the stage obtained by multiplying its compact support by $L$ on the left
and $R$ on the right.

This is an internal application of `Langlands.Analysis.mem_closure_isOrbitFinite`.
The source stages are complete by `ArchTest.source_complete`. Right
translation commutes with the word derivatives by `ArchTest.word_mulRight`.
Inversion exchanges the two subgroups and is continuous between the
corresponding stages by the Fréchet closed graph argument, using continuity
of point evaluations. This gives the joint continuity required for the
compact group action. The affine linear embedding theorem gives a faithful
matrix representation. Entries on each factor of $L\times R$, viewed in
$\mathbb C$, separate points and have finite-dimensional left translation
span by matrix multiplication. Compact averaging therefore applies.

In the finite inequalities of `LimitsStatement` this choice restricts the
source tests to compact types. The uniform estimates on the auxiliary
witnesses over compact families are still required.
