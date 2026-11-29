# The induced progenerator for opposite maximal parabolics

`inducedProgeneratorMaximalOpposite_of_maximalLeviReducibility` derives
`InducedProgeneratorMaximalOppositeStatement.{u, v}` from
`MaximalLeviSupercuspidalReducibilityStatement.{u, max u v}`. This is a route
to the maximal-Levi step of Renard VI.10.1 using the reducibility theorem of
VII.1.3 and the geometric lemma VI.5.3.

## Reduction to disjoint inertia

Let \(P\) and \(Q\) have the same Levi \(M\). Write \(A\) for the compact
induction of the given norm-kernel summand, \(\rho\) for the universe lift of
\(\pi\), and \(D\) for its inertia class. The induction comparison for equal
parabolic ranges handles that case. If an element outside \(M(F)\) normalizes
the embedded Levi and intertwines \(\rho\) with an unramified twist, the proof
transfers the intertwiner along the universe lift and invokes
`inducedProgeneratorIso_of_inertialNormalizer`. The remaining case has two
distinct maximal parabolics and no such normalizer. An inertia relation between
\(\rho\) and a normalizer pullback would give the excluded intertwiner by
evaluating at the inverse normalizer.

## Maps to induced representations

For \(R=P,Q\), the common-Levi geometric filtration gives a projection
\(r_R i_R A\to A\) through which every map to a Levi block object factors
uniquely. To recognize the identity grade in this self-pair, a normalizer
representing the identity double coset belongs to \(R(F)\). Such an element
preserves \(R\) by conjugation. The maximal-Levi normalizer dichotomy then puts
it in \(M(F)\), since exchanging the two distinct parabolic ranges is
impossible. By first adjointness, the counit \(r_R i_R A\to A\) factors through
this projection by an endomorphism of \(A\). Faithfulness of \(i_R\) makes the
counit epic. Projectivity of \(A\) gives a section and hence a one-sided inverse
for the endomorphism. In the domain \(\operatorname{End}(A)\) this is a
two-sided inverse. Adjunction naturality now identifies the induction map
\(\operatorname{Hom}(A,X)\to\operatorname{Hom}(i_R A,i_R X)\) with a bijection
for each Levi block object \(X\).

The mixed projections \(r_Q i_P A\to A\) and \(r_P i_Q A\to A\) transpose to
\(f:i_P A\to i_Q A\) and \(g:i_Q A\to i_P A\). The Hom bijections for the
mixed projections and for induction show that precomposition by \(f\) is
bijective on maps to \(i_Q X\), and precomposition by \(g\) is bijective on
maps to \(i_P X\).

## Irreducible Levi quotients and the two composites

For irreducible \(\sigma\) in \(D\), both \(i_P\sigma\) and \(i_Q\sigma\) are
irreducible by the maximal-Levi reducibility criterion. The geometric
filtration of \(r_Q i_P\sigma\) has one grade isomorphic to \(\sigma\), and
all other grades are irreducibles outside \(D\). Here supercuspidality of
\(\sigma\) follows from that of \(\rho\) by twisting and isomorphism. Inertia
is respected by the normalizer pullbacks. Projectivity of \(A\) lifts a
nonzero map \(A\to\sigma\) to the level of the filtration containing that
grade. Its composite into \(r_Q i_P\sigma\) is nonzero, so the direct summand
in \(D\) provided by the compact-restriction inertia decomposition is
nonzero. The filtration gives finite length, and an irreducible quotient of
the summand must be isomorphic to \(\sigma\) by the graded subquotient lemma.
Projection onto the summand followed by that quotient yields a nonzero map
\(r_Q i_P\sigma\to\sigma\). Adjunction gives a nonzero map between
\(i_P\sigma\) and \(i_Q\sigma\), hence an isomorphism.

The induction Hom bijections express the two composites of \(f\) and \(g\)
as inductions of endomorphisms of \(A\). For an irreducible quotient
\(b:A\to\sigma\) of \(A\), an induced map \(i_P b\) killed by the composite
starting at \(i_P A\) would also be killed after postcomposing with the
isomorphism \(i_P\sigma\cong i_Q\sigma\). The two mixed Hom bijections imply
\(i_P b=0\), which forces \(b=0\). The argument for \(i_Q\) uses the inverse
isomorphism. An endomorphism of \(A\) that is not epic has a nonzero finitely
generated cokernel and therefore kills a nonzero map to an irreducible
quotient. Both endomorphisms are thus epic. Projectivity of \(A\) and the
domain property of \(\operatorname{End}(A)\) make them invertible. The two
composites are invertible, so \(f\) is an isomorphism.

The source is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, VI.10.1 Lemma (printed p. 207,
PDF p. 213), VII.1.3 Theorem (printed pp. 224–226, PDF pp. 230–232),
and VI.5.3(iii).
