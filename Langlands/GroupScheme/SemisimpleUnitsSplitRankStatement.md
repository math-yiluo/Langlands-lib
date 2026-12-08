# The split rank of the unit group of a semisimple algebra

`SemisimpleUnitsSplitRankStatement` is a proposition; this module states it and does not prove
it.

## Statement

Let `k` be a field of characteristic zero and `A` a finite-dimensional semisimple `k`-algebra
(`IsSemisimpleRing A`). Let `G` be an affine group scheme over `k`
(`GroupScheme (Spec (CommRingCat.of k))` with `IsAffine G.X.left`). Suppose that for every
commutative `k`-algebra `R` there is a group isomorphism `e R : G(R) ≃* (R ⊗[k] A)ˣ` between the
points of `G` with coefficients in `R` (`G.affinePoints R`) and the units of `R ⊗[k] A`, natural
in `R`: for a `k`-algebra map `f : R → R'`, `e R'` of the image of `z` under `G.affinePointMap f`
is the image of `e R z` under the map induced by `f ⊗ id_A`. Then

`splitRank G = Module.length A A`,

where `splitRank` is the `k`-split rank (`Langlands.GroupScheme.splitRank`) and
`Module.length A A` is the length of `A` as a left module over itself.

So `G` is the group scheme of units of `A`. The Library constructs one such group scheme from a
basis (`FiniteAlgebraUnits.groupScheme`, with `FiniteAlgebraUnits.affinePointsEquiv` and
`FiniteAlgebraUnits.affinePointsEquiv_naturality`). The statement applies to any affine group
scheme with such a natural description of its points, for example to models of centralizers
given by their functors of points.

## Why it is true

By Wedderburn's theorem `A ≅ ∏_i M_{m_i}(D_i)`, with division algebras `D_i` whose centres `K_i`
are finite extensions of `k`. Both sides are additive over the factors. The module
`M_m(D)` over itself is the direct sum of `m` copies of the simple module `D^m`, so
`Module.length A A = ∑_i m_i`. On the group side, `G` is the product of the Weil restrictions
`R_{K_i/k} GL_{m_i}(D_i)`. In characteristic zero `K_i/k` is separable, and the `k`-rank of
`R_{K_i/k} H` equals the `K_i`-rank of `H` for reductive `H` (Borel–Tits, *Groupes réductifs*,
Publ. Math. IHÉS 27 (1965), 6.21 (i), printed p. 112). The diagonal torus `G_m^{m}` of
`GL_m(D)` is a maximal `K`-split torus, so the `K_i`-rank of `GL_{m_i}(D_i)` is `m_i`.

## Use

At a split unramified chart of a unitary similitude group, let `γ ∈ G(ℚ_p)` be semisimple, let
`x` be stably conjugate to `γ`, and let `δ ∈ G(L)` have ordered Frobenius norm geometrically
conjugate to `γ`. Then the centralizer of `x` and the Frobenius twisted centralizer of `δ` are
the unit groups of finite-dimensional semisimple `ℚ_p`-algebras (Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §1,
printed pp. 3–4, and the paragraph before Lemma 3.6, printed p. 26, for the matrix factors).
Semisimplicity of the norm is needed: for a unipotent `δ = (I + E₁₂, 1)` in `GL_2 × G_m` the
twisted centralizer is `G_m² × G_a`, which is not reductive. The sign `(-1)^{r_x - r_δ}` of the
singular orbital identity compares the split ranks of models of these centralizers. This statement turns it into a comparison
of lengths, which is the form produced by the germ identity on products of inner forms.
