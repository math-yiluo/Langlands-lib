# Two Lie algebra inputs for comparing nearby grade kernels

These are internal statements motivated by `GradeKernelLieMassStatement` in
`FacetGradeKernelVolumeInputs`. The intended comparison uses the change of a
toral vector under the adjoint action to compare group cosets with lattice
cosets. This module states the two inputs and gives no proofs.

Both statements use a chart `C` on roots `R` normalized by words `w` on
`W`, a transport `t` realized by `C`, a finite residue field `k`, and the
valued field, frames and tame grading of the mass statement. Write
`p = ringChar k`. In both statements `WaldspurgerGood N p` holds and the
character lattice has rank at most `N`.

## Choosing a direction

For an integral linear functional `c` on the character lattice, form the
set consisting of zero and all the integers `c(α)` for roots `α` in `R`.
`SeparatesWeights R p c` says that for any two different integers in this
set, `p` does not divide the absolute value of their difference. Several
roots may have the same weight.

`SeparatingDirectionStatement` concerns two rational positions `z` and
`z'` satisfying the transport equations and differing on some root in
`R`. It asserts the existence of such a separating `c` invariant under
every `t.weight τ` on the full character lattice. It vanishes on every
root where `z` and `z'` agree and is nonzero on at least one root in `R`.
The vanishing condition allows a displacement along `c` to preserve all
previous root equalities. Separation is designed to make the differences
of distinct weights units when comparing eigenspaces.

## Brackets and depth

`StrictLatticeBracketStatement` concerns one rational position `z`
satisfying the transport equations. For every coordinate system `f` of
`C`, every rational depth `d` and rational Lie vectors `Y` and `X`, it
asserts

\[
Y\in\mathfrak g_{z,0+},\quad X\in\mathfrak g_{z,d}
\quad\Longrightarrow\quad [Y,X]\in\mathfrak g_{z,d+}.
\]

Here the weak and strict lattices are `f.lattice` and `f.strict` of
`FacetReduction`. In particular, the change of a toral vector by an
element of the strict depth-zero lattice contributes a bracket that
vanishes in the grade of depth `d`.
