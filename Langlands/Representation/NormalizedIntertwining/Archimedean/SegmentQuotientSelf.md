# A block is the segment quotient of length one of itself

## Content

`isSegmentQuotient_self_zero δ hδ hd h` proves `IsSegmentQuotient δ δ 0 hd h 0`
for an irreducible admissible block `δ` of `GL_d(F)` (`F = ℝ` or `ℂ`, `d > 0`).
The exponent is written `-(0 : ℕ)/2` there. The underlying identification
(`OneBlock.inducedSpace_eq`) holds for every block: the induction `I(δ, 0)` from
the one-block shape is the `(𝔤, K)`-module of `δ` itself. The hypothesis that `δ`
is irreducible and admissible is needed only for the first conjunct of
`IsSegmentQuotient`. A block with zero function space, for example, satisfies the
identification but is not irreducible.

MW define `J(δ, a, b)` for a discrete series `δ` and real `a, b` with
`b - a ∈ ℕ` (§I.5, p. 612): it is the irreducible quotient of the induced
representation `δ[b] × ⋯ × δ[a]`. In `IsSegmentQuotient J δ k hd h a` the segment
is `[a, a + k]`. The theorem is used for discrete series `δ`, and then it says
that `δ` is `J(δ, 0, 0)`, the case of the segment `[0, 0]` of length one. So a
product presentation of a block by discrete series is also a presentation by
Speh blocks of length one, as Proposition I.10 requires.

Auxiliary results:

* `ofEq_mem_coefficientIntertwiners`: two equal spaces of smooth functions on
  `GL_N(F)`, each stable under right translation by `K` and under right
  derivatives, have the same `(𝔤, K)`-module. The identification
  `LinearEquiv.ofEq` of their `K`-finite functions is a map of `(𝔤, K)`-modules.
* In the namespace `OneBlock`, facts about `repeatedShape 0 d hd h`, the shape
  with the single block `i₀` of size `d`:
  * `eq_i₀`, `prod_eq`, `index_val` and `eq_index`: every block index is `i₀`,
    and the indexing of entries is the identity;
  * `leviEmbedding_eq`: the Levi embedding is `m ↦ m i₀`;
  * `eq_one_of_mem_unipotentSubgroup`: the unipotent radical is trivial;
  * `inducingCharacter_eq_one`: the inducing character at the parameter
    `-(0 : ℕ)/2 + 0 − c` is `1`, because the half-sum exponent
    `blockHalfExponent` of the only block is an empty sum;
  * `inducedSpace_eq`: the induced space `inducedSpace (fun _ => δ) (…)` equals
    `δ.space`.

## Proof

For `inducedSpace_eq`: a function in `δ.space` is smooth, and so are all its
iterated right derivatives (`δ.derivative`). Each of them is covariant, since the
unipotent radical is trivial, the inducing character is `1`, and the slice of
`f` at `g` is the right translate of `f` by `g`, which lies in `δ.space`
(`δ.translate`). Conversely, an element `f` of the induced space has slice
at `1` in the Levi product of `δ`. The linear map `φ ↦ (g ↦ φ(fun _ => g))`
sends the Levi product into `δ.space` and sends that slice back to `f`.

`isSegmentQuotient_self_zero` then takes for `q` the identification of the
`K`-finite functions of the two equal spaces. It is surjective, and it is a map
of `(𝔤, K)`-modules by `ofEq_mem_coefficientIntertwiners`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674: the representations `J(δ, a, b)` of
§I.8, p. 633, and their use in §I.10, p. 639.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
