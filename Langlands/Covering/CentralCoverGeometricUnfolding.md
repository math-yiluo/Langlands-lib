# Geometric-lemma integrals on an adelic covering

`CoverGeometricUnfoldingStatement` works over a number field \(F\) with an
affine group scheme \(G\) locally of finite type. It uses the four geometric
unipotent radicals and the subgroup decompositions in `UnfoldingSubgroupStructure`.
The schemes \(P,P',V,U',V'\) are affine and their specified maps into \(G\)
are closed immersions. The finite central topological covering of \(G(\mathbb A_F)\)
has a rational splitting and continuous homomorphic lifts of the four adelic
radical images. Each lift agrees with the rational splitting on its rational
intersection.
The continuous function \(\Phi\) is invariant under the lifted source
radical \(U\) and under the lifted rational points of the inner
radical \(U'\). When the norm integral over
\((V(F)\cap wP(F)w^{-1})\backslash V(\mathbb A_F)\) is finite,
`coverGeometricUnfolding` identifies the integral over this quotient
with the integral of the \(U'\)-constant term over
\((V'(F)\cap wU'(\mathbb A_F)w^{-1})\backslash V'(\mathbb A_F)\).
The \(U'\)-constant term is integrable on the latter quotient.

On a contained unipotent image, the compatibility of the lifts follows
from their equal projections and the surjectivity of positive powers.
To compare the two lifts across conjugation, the proof represents
\(U'\cap w^{-1}V'w\) as a scheme-theoretic intersection and uses
`unipotentClosedSubgroup` to obtain unipotence. The conjugation identity
for lifts on this image makes evaluation well-defined on products of
the form \(u'w^{-1}v'\).

`unipotentProductExtension` extends these evaluations to a measurable
function on the projection group. Its inherited invariance under
\(U(\mathbb A_F)\) and \(U'(F)\) suffices for
`geometricLemmaUnfolding_of_structure_of_rational_radical_invariant`.
The proof applies this base identity at the identity of the projection
group, with the original covering argument built into the extended
function. The evaluation formula of the extension identifies the
integrands on both sides, using the same normalized quotient measures.
This is the identification of the inner terms in Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, §6.10,
pp. 208–209, in the proof of (6.17).
