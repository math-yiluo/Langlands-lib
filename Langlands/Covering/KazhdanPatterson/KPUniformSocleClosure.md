# Closure of the Jacquet words of a subrepresentation under adjacent corrections

The helper maps `eigenSubrepMap` and `eigenSubrepCodRestrict` restrict an
intertwiner to the eigenspaces of an element commuting with the group, and
corestrict an intertwiner from a representation on which that element acts by
a scalar. Both preserve injectivity. `exists_scalar_eq_of_eigenvector` states
that in a representation filtered by pieces on which `z` acts by scalars `c i`,
every nonzero eigenvector of `z` has eigenvalue some `c i`, because the nodal
polynomial of the `c i` annihilates the action of `z`.

The main results concern a central cover `σ` of `GL_{md}(F)` by `μ_n(F)` over a
nonarchimedean local field, with `n` nonzero in `F` and an open local splitting.
They also concern the uniform covered Levi `M̃_I` with `m` blocks of size `d` and
the covered Levi `M̃_J` merging the blocks `k` and `k + 1`.

`kpAdjacentInduction_isSubrepresentation_jacquet` embeds a cuspidal
representation `X` of `M̃_I` in the Jacquet module along `M̃_I` of its relative
induction to `M̃_J`. It assumes an element `z` of `M̃_I`, commuting with `M̃_I`,
that acts by distinct scalars `a ≠ b` on `X` and on its transposed word. The
two-factor filtration `kpLeviSelfJacquet_two_factor_filtration` has grades `X`
and the transposed word, so the `a`-eigenspace of `z` is isomorphic to `X`
(`eigenEquivGraded`).

`kpUniformWord_occurs_of_adjacent_descent` assumes the following data.

* `A` is an irreducible cuspidal representation of `M̃_I`.
* `z` commutes with `M̃_I` and acts on `kpUniformWord A e` by `f e`, with `f`
  injective.
* `y` in `M̃_I` commutes with `M̃_J` and acts on `kpUniformWord A e` by `gk e`.
  These scalars satisfy `gk (e * s_k) = gk e`, and `gk e = gk e'` forces
  `e' = e` or `e' = e * s_k`.
* `Y` is a representation of the whole cover with an injective intertwiner into
  the induction `P` of `A`.
* `e (k) < e (k + 1)`.

If the word `e * s_k` embeds in the Jacquet module of `Y` along `M̃_I`, then the
word `e` embeds as well. The proof uses the filtration
`kpUniformAdjacentMergeFiltration` of the Jacquet module of `P` along `M̃_J`.
`y` acts on its grades by the scalars `gk (ε i)`, which are distinct
(`kpLeviInduction_smul_of_commute`). By transitivity of Jacquet modules and
`kpLeviJacquet_eigenspaceIso`, the word `e * s_k` lies in the Jacquet module of
the `gk e`-eigenspace of the Jacquet module of `Y` along `M̃_J`. That eigenspace
is nonzero. Its eigenvalue is a grade scalar whose word increases at `k`,
namely `e`. So the eigenspace embeds in the relative induction of
`kpUniformWord A e`. The relative Jacquet module of its image contains the
transposed word, so the image is everything
(`kpAdjacentRelativeJacquet_subrepresentation_eq_top`). The relative Jacquet
module of the induction contains `kpUniformWord A e`, which therefore embeds in
the Jacquet module of `Y`. This is the closure step in the proof of Kaplan,
Lapid and Zou, Proposition 7.2, following Lapid and Mínguez, Appendix A.
