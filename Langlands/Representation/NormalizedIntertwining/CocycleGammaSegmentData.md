# Square-integrable data of an irreducible representation and of its contragredient

Let `F` be a `p`-adic field with topological data `T`, and let `π` be an
irreducible smooth complex representation of `GL_n(F)` with `n > 0`. The module
produces essentially square-integrable Langlands data for `π` and for its smooth
contragredient `π̃` whose blocks correspond under contragredience. This is the
classical description of the contragredient of a Langlands quotient: if `π` is the
Langlands quotient of `δ_1 × ⋯ × δ_k`, then `π̃` is the Langlands quotient of the
product of the `δ̃_i` in reversed order.

## Declarations

- `RankIso.contragredient`: if `A` and `B` are rank-isomorphic smooth
  representations of general linear groups (`Classification.RankIso`: equal ranks,
  and isomorphic after transport along that equality), then so are their smooth
  contragredients. After the equality of ranks is substituted, this is
  `SmoothRep.contragredientIso` applied to the isomorphism.
- `rankIso_contragredient_of_eq`: for a segment product datum `D` and equal block
  indices `j = k`, the contragredients of the blocks `j` and `k` of `D` are
  rank-isomorphic. It lets the proof compare blocks whose indices are equal only
  propositionally (`(i.rev).rev = i`).
- `exists_squareIntegrableData_contragredient`, the main theorem: there are
  square-integrable Langlands data `d` and `d'` of total rank `n` (type
  `SquareIntegrableLanglandsDatum`), and a bijection `a` from the blocks of `d` to
  the blocks of `d'`, such that
  - `π` is a Langlands quotient of `d` (`IsLanglandsQuotient`: `π` is an
    irreducible quotient of the standard module of `d`);
  - `π̃` is a Langlands quotient of `d'`;
  - for every block index `i`, the block `a i` of `d'` is rank-isomorphic to the
    contragredient of the block `i` of `d`.

## Proof

1. `multisegmentHeadExhaustion` gives a segment product datum `D` that is
   precedence ordered, has segment heads, and has `π` as its irreducible head
   (`SegmentProductDatum.IsLanglandsHead`).
2. `SegmentProductDatum.IsLanglandsHead.contragredient` shows that the reversed
   dual datum `D.dualReverse` has the same three properties for `π̃`. Its block `i`
   is the contragredient of the block `i.rev` of `D`
   (`SegmentProductDatum.dualReverse`).
3. `orderedSegmentSquareIntegrableConversion`, applied to `D` and to
   `D.dualReverse`, gives square-integrable data `d` and `d'`, isomorphisms
   `D.induced ≅ d.induced` and `D.dualReverse.induced ≅ d'.induced`, and block
   bijections `σ₁` and `σ₂` such that the block `j` of `D` is rank-isomorphic to the
   block `σ₁ j` of `d`, and likewise for `D.dualReverse`, `σ₂` and `d'`.
4. Transporting the irreducible quotient maps along these isomorphisms
   (`IsIrreducibleQuotient.of_equiv`) shows that `π` is a Langlands quotient of `d`
   and `π̃` one of `d'`.
5. Put `a = σ₂ ∘ rev ∘ σ₁⁻¹`. For a block `i` of `d`, let `j = σ₁⁻¹ i`. The
   contragredient of the block `i` of `d` is rank-isomorphic to the contragredient
   of the block `j` of `D` (`RankIso.contragredient`), which is the block `j.rev`
   of `D.dualReverse` (`rankIso_contragredient_of_eq` with `j.rev.rev = j`), and
   that block is rank-isomorphic to the block `σ₂ j.rev = a i` of `d'`.
