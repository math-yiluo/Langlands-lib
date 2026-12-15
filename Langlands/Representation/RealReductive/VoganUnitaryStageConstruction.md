# Constructing the unitary stage

`unitaryStageOfNonpositive` constructs a `VoganUnitaryStage` for a parabolic
pair $P$ and an exponent $\nu$ whose real part is nonpositive on the trace
duals of the positive roots. This is the parabolic geometry of Vogan,
*Representations of Real Reductive Lie Groups* (1981), Definitions 4.2.1–4.2.2,
printed pp. 149–151. The equivalence of inductions uses induction by stages,
Proposition 4.1.18, printed pp. 147–148.

Take $B$ to be the outer pair defined by the trace dual of $-\operatorname{Re}\nu$.
By symmetry of the trace form, its regular element lies in the closed positive
chamber of $P$. The construction `zeroLeviRealization` uses the usual zero
Levi of $B$ as a reductive subgroup. Its Lie algebra is the image of the
intrinsic zero Levi algebra under inclusion by `mem_zeroLevi_lieAlgebra`.
Inside this group form the pair $T$ by restricting $P$ via
`zeroLeviParabolic`. Its split component is the intersection of the original
split component with the zero Levi algebra, by the split projection formula.

The refinement of $B$ by $T$ recovers the original split part and nilradical
by the closed chamber condition. Thus the zero Levi of $T$ maps onto the
zero Levi of $P$. The nilradical of $P$ is the sum of the two nilradicals.
The outer nilradical is disjoint from the zero Levi algebra by independence
of root spaces, so intersection with that algebra recovers the inner
nilradical. The corresponding group factorization and inclusion of centralizers
show that the induction subgroup of $P$ lies in that of $B$.

The inner split component is trace orthogonal to the outer regular element,
so the restricted exponent has zero real part. Finally,
`unitaryStageOfNonpositive_equivalence` applies
`exists_zeroLeviParabolicInductionEquivalence`. The inner coefficient is the
original action pulled back along the zero Levi inclusion and both exponents
are restrictions, exactly as in the constructed stage.
