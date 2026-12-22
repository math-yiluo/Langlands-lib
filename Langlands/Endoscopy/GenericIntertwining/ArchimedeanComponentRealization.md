# Reflection and Weyl transport in a common realization

`Component.Realized` expresses the common ambient algebra, adjoint
involution and compact reflection of an open inclusion of index two.
This derives a bridge between the orthogonal situation of AGIKMS
(arXiv:2410.13504v3, §§1.2–1.3, §1.7, Appendix A.6) and the smooth
section, lift and quotient constructions. The directions for the induced
curves are identified with the ambient Lie algebra by the inclusion.
`Realized.smooth_iff` reindexes the derivative witnesses in both directions.

`outer` supplies the action on a conjugate parabolic pair by compact
conjugation. If the reflection lies in the ambient parabolic, it preserves
the split space by the compact Levi theorem. It normalizes the parabolic,
so the conjugation formulas for zero Levi, radical and half sum of roots
give `selfOuter` with the original pair at both ends. Its action on the
split space is the ambient adjoint action. This allows a nontrivial action,
in particular on a residual split plane.

Given the equality of the subgroup parabolic with its induction subgroup,
`stable_parabolic` obtains the full parabolic as both charts of that
induction subgroup. `missing_parabolic` gives just its image if no element
of the other chart lies in the parabolic. Both statements use the pullback
of the ambient parabolic along the inclusion. Neither requires an ambient
Langlands decomposition.

Finally `weyl_cases` factors each $g$ taking one split space to another.
For $g=i(w)$ it constructs a subgroup Weyl lift on the original pair.
For $g=i(w)\varepsilon$ the lift starts on the conjugate pair. Its pullback
on split directions followed by that of the reflection gives
$\operatorname{Ad}(g^{-1})$, as required by the inverted section convention
of `ArchimedeanWeylComponents`.
