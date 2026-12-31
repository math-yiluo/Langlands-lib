# Grade actions and shifts by an apartment cocharacter

For an apartment cocharacter with integral pairing `w`, write `l` for the
corresponding rational direction. Let `x` be any rational point obtained by
evaluating this cocharacter. Suppose `g` and `g' = x g x⁻¹` fix `v`, `v - l`
and `v + ε l` with `ε > 0`. Then `g' g⁻¹` acts trivially on all grades at `v`.
This comparison is used to remove one of the two factors in a decomposition
along opposite rays, modulo the grade kernel.

Let `πⱼ` project onto cocharacter weight `j`. Base change of the rational
projector gives the geometric projector, whose coordinates are described
by `InApartment.weightPart_coords`. The depth bound at `v` of a
weight-`j` vector is equivalent to the bound with depth increased by `a j`
at `v + a l`. The projections preserve all depth lattices.

For input of depth `d`, the block `πᵢ Ad(g) πⱼ` takes values at depth
at least `d + a (j - i)` when `g` fixes `v + a l`. For `i < j` use
`a = ε` and for `i > j` use `a = -1`. Thus every off-diagonal block
lands in the strict lattice. This applies also to `g'`. On the diagonal,
the scalar action of `x` on each weight shows that the blocks of `g` and
`g'` agree exactly. In Lean the scalar identity follows by induction over
the sum of the rational weight spaces.

Summing the blocks gives `InApartment.difference_strict`. Applying the
result to `Ad(g⁻¹) X` gives equality of leading terms for `X` and its
image under `g' g⁻¹`, the criterion for the grade kernel.
