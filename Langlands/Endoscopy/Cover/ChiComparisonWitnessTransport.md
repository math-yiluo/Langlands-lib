# The output of the χ-data comparison read on an equivalent family of witnesses

Module `Langlands.Endoscopy.Cover.ChiComparisonWitnessTransport`. It proves
`ChiComparisonWitnessStatement` of `Langlands.Endoscopy.Cover.QuasiSplitComparison`, the output
of `ChiComparisonLaw` (`Langlands.Endoscopy.Cover.ChiDataComparison`; Kaletha, *On L-embeddings
and double covers of tori over local fields*, Definitions 3.2.1 and 3.4.5 and the canonical map
(4.1.1), compared with Langlands–Shelstad, *On the definition of transfer factors*, §2.6) read
on any family of matrix parts equivalent to its `classicalMap` witnesses.

## Statement

Let `ChiComparisonLaw C P b q art L j x s p f` hold for data over a field `E`, let `χ` be good
χ-data for the roots (`IsChiDatum` and `IsContinuousChiDatum` for `rootFinset E i`), and let
`Witness : (W → GL_n(ℂ)) → Prop` hold of `c` exactly when `c` is the matrix part of a χ-data
embedding, `IsChiEmbedding L.group P b … (weilChi q art χ) j x s c`. Then there is a genuine
character `θ` with `D.HasChiCharacter (χ ∘ Subtype.val) θ` such that

- every witness `c` is the Weil matrix (`HasWeilMatrix q L j ξ c`) of a twist `ξ` of the
  canonical embedding by `θ`, for some representatives `A` (`IsChiTwist C q art L p f χ θ A ξ`);
- every such twist has a witness as its Weil matrix;
- any two witnesses `c`, `c'` satisfy `c'(w) = j(h) c(w) j(h)⁻¹` for all `w ∈ W`, for one
  `h ∈ T̂_E`.

## Proof

`ChiComparisonLaw.witness_transport` proves this from `ChiComparisonLaw`, in which the
predicate `classicalMap χ` is, by its definition there, exactly the `IsChiEmbedding` condition
of the statement.

1. Applied to the good χ-data `χ`, `ChiComparisonLaw` gives a genuine character `θ` with the
   χ-data normalization of `χ` (the existence part of its unique existence), and for this `θ`
   three of its conditions: every twist by `θ` has a Weil matrix satisfying `classicalMap χ`;
   every `c` satisfying `classicalMap χ` is the Weil matrix of a twist by `θ`; and any two
   twists `ξ`, `ξ'` by `θ` (for representatives `A`, `B`) are conjugate,
   `ξ'(y) = (j(h), 1) ξ(y) (j(h), 1)⁻¹` for one `h` and all `y`.
2. The first two items of the statement are the second and first of these conditions,
   rewritten with the equivalence `Witness c ↔ classicalMap χ c` in the appropriate direction.
3. For two witnesses `c`, `c'`, the previous item gives twists `ξ`, `ξ'` with Weil matrices `c`,
   `c'`, and the conjugacy condition gives `h`. At the point `y = weilPoint 1 q 1 w` of the Weil
   form, `HasWeilMatrix` gives `ξ(y) = (j(1) c(w), w) = (c(w), w)` and likewise for `ξ'`, so
   the first components of the conjugacy relation give `c'(w) = j(h) c(w) j(h)⁻¹` (`simp`
   evaluates `j(1) = 1` and the products and inverse in `GL_n(ℂ) × W` componentwise).

`chiComparisonWitnessStatement` introduces the binders of `ChiComparisonWitnessStatement` and
applies `ChiComparisonLaw.witness_transport`.
