# Reduced projective modifications of normal schemes

`AlgebraicGeometry.exists_projectiveModification_isIso_c` applies to a
proper normal scheme \(X\) over an affine Noetherian scheme \(S\). It
constructs a morphism \(p\colon Y\to X\) with \(Y\) reduced, both \(p\) and
\(Y\to S\) H-projective, and \(\mathcal O_X\to p_*\mathcal O_Y\) an
isomorphism.

The proof applies `exists_isProjectiveMorphism_chowModification_of_isAffine`
to obtain a modification that is an isomorphism over a dense open \(U\).
In its source the ideal `Scheme.Opens.reducedClosureIdeal` of the inverse
image of \(U\) is the vanishing ideal of its topological closure. The closed
immersion defined by this ideal preserves both projectivity conditions
under composition. Over \(U\) it restricts to a surjective closed immersion
into a reduced scheme and hence is an isomorphism. The inverse image of
\(U\) is dense in the reduced closure by construction. [EGA II, Théorème
5.6.1(a), p. 106](https://www.numdam.org/article/PMIHES_1961__8__5_0.pdf#page=103).
[The Stacks Project,
Chow's lemma, Lemma 30.18.1](https://stacks.math.columbia.edu/tag/0200)
and [Remark 30.18.2](https://stacks.math.columbia.edu/tag/0201).

A locally Noetherian normal scheme is a disjoint union of integral normal
schemes. Intersecting their images with arbitrary opens gives a basis of
integral opens. Over each member of this basis, the modification identifies
dense opens of the source and target. The source of the restriction is
integral because it is reduced and the identified dense open is
irreducible. The restriction is birational, so
`isIso_c_of_isBirational_of_isNormal` gives an isomorphism of its structure
sheaf with the direct image. The induced map on sections is thus an
isomorphism on the basis, and `TopCat.Sheaf.isIso_iff_isIso_basis` gives the
global result. [The Stacks Project, Stein factorization, Lemma
37.53.6](https://stacks.math.columbia.edu/tag/0AY8).
