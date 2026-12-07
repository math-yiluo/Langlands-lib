# Algebraization of vector bundle morphisms from comparison of global sections

`properAnalyticLocallyFreeHomAlgebraization_of_cocycleSections` proves
`ProperAnalyticLocallyFreeHomAlgebraizationStatement` assuming
`ProperAlgebraicCocycleSectionsStatement`. For finite locally free modules `E` and `E'` on a
smooth proper complex scheme, the conclusion lifts each morphism between their analytifications
to an algebraic morphism `E ⟶ E'`.

## Proof

The opens on which both modules are finite free form a basis. For any point of an open, intersect
that open with a trivializing neighborhood of the point for each module and restrict both
trivializations. Choose frames on all these common trivializing opens. Each frame gives a basis of
sections on every subopen, and restriction takes each basis element to the corresponding basis
element on the smaller open.

On a common subopen of charts `a` and `d`, let `C^E_ad` and `C^E'_ad` be the matrices taking
coordinates in chart `d` to coordinates in chart `a`. The definition `regularHomFrameChange`
forms `(C^E_da)ᵀ ⊗ₖ C^E'_ad`. The vectors on which it acts stack the columns of the morphism
matrix, with the source index first and the target index second. Restriction commutes with the
frame changes. Composition of changes of basis and `Matrix.mul_kronecker_mul` give the
regular matrix cocycle on overlaps.

The pullback transports the chosen free frames to holomorphic frames. The unit of the
pullback–pushforward adjunction sends their basis elements to the corresponding analytic basis
elements and applies scalar analytification to their coefficients. Consequently, the holomorphic
changes of frame are the entrywise analytifications of the regular ones. The holomorphic
morphism has a matrix `M_a` in each pair of frames. On an overlap, its two matrices satisfy
`M_a = C^E'_ad M_d C^E_da`, using the holomorphic changes of frame. Applying `Matrix.vec` and
`Matrix.kronecker_mulVec_vec` makes these matrices a holomorphic cocycle section. The
global-sections hypothesis lifts its entries to regular functions on the charts.

`Matrix.toLin` turns the lifted matrices into linear maps on sections of the basis opens.
Composing each map with the adjunction unit for `E'` gives the adjoint transpose of the given
holomorphic morphism on that open. This follows by comparing coefficients on each source basis
element. The unit for `E'` is injective there because scalar analytification is injective on
Zariski opens of a smooth complex scheme. Naturality of the unit and of the adjoint transpose
then gives compatibility of the lifted maps with restriction between basis opens.
`Langlands.Scheme.Modules.BasisHomGluing.exists_hom_of_basis` glues these maps to a morphism
`E ⟶ E'`. Equality after composition with the unit can be checked on the same basis.
Transposing gives the required equality of analytic morphisms.

## Source

SGA 1, Exposé XII, Corollaire 4.3 and Théorème 4.4(1), reduce fullness to comparison of global
sections of the sheaf of homomorphisms. The matrices above implement this reduction in
finite free coordinates. See printed pp. 249–250, PDF pp. 265–266, in the recomposed edition
arXiv:math/0206203v2 (literature ID `sga1-arxiv-math-0206203v2`, SHA-256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`).
Serre's projective version is in *Géométrie algébrique et géométrie analytique*, n. 12,
Théorème 2, printed p. 19, PDF p. 20 (literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`).
