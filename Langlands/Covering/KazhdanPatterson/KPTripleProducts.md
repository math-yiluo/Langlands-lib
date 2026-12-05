# Products of three genuine representations

Kaplan, Lapid and Zou write `(π₁ × ⋯ × πₖ)_ω` for the normalized parabolic induction of the
metaplectic tensor product of irreducible genuine representations `πᵢ` at a compatible
genuine character `ω` (§5.2, printed p. 1069). Proposition 5.2(4), relation (5.3), is
induction in stages for these products; they derive it from Corollary 4.11 (associativity of
the metaplectic tensor product) and Proposition 5.1, and by Remark 4.12 the intermediate
central characters do not matter.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

This module specializes induction in stages to three factors, in the language of
`IsKPInducedProduct` (module `KPInducedProduct`), and restates two further Library statements
for a single family of cocycles:

- the one-block statement `KPOneBlockProductStatement` (induction along the one-block shape
  of a metaplectic tensor product of `(π)` gives back `π`), as `KPOneBlockProductFor`;
- Corollary 5.5 of Kaplan, Lapid and Zou (`KPProductIrreducibilityCriterionStatement`), as
  `KPProductIrreducibilityCriterionFor`, with a two-factor form.

As in `KPInducedProduct`, a product is meant in the sense of `IsKPInducedProduct`; it is the
source's product `(π₁ × ⋯ × πₖ)_ω` when the factors are irreducible and `ω` is compatible
with them (see the *Scope* section of `KPInducedProduct.md`). Every lemma below that speaks of
products assumes irreducible factors.

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a
local split extension and `ε` is a faithful character of `rootsOfUnity n F`. The statements
`KPProductAssociativityFor` (module `KPSegmentEmbedding`), `KPOneBlockProductFor` and
`KPProductIrreducibilityCriterionFor` are the bodies of the corresponding Library statements
for one such family; each has a bridge from the Library statement for the
Kazhdan–Patterson cocycles `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` twisted by `c`.

## Declarations

### Shapes and families

- `BlockShape.ofTriple a b c`: the ordered three-block shape `(a, b, c)` of `GL_n`, for
  positive `a, b, c` with `a + b + c = n`. `ofTriple_length`: it has three blocks.
- `BlockShape.ofPair_reverse`: reversing the pair shape `(a, b)` gives the pair shape
  `(b, a)`.
- `blockTripleFamily x y z`: the family over the blocks of `ofTriple a b c` with entries
  `x, y, z` (for any type family `T : ℕ → Sort _`).
- `leftTripleRefinement`: the refinement of the pair shape `(a + b, c)` that splits the first
  block into `(a, b)` and keeps the second as one block. `rightTripleRefinement`: the
  refinement of `(a, b + c)` that keeps the first block and splits the second into `(b, c)`.
  `leftTripleRefinement_length_pos`, `rightTripleRefinement_length_pos`: every refined block
  is nonempty.
- `leftTriple_flatten_length`, `rightTriple_flatten_length`: both flattened shapes have
  three blocks. `leftTriple_flatten_val`, `rightTriple_flatten_val`: the position in the
  flattened shape of the refined block `(i, l)` is `l` for `i = 0` and `2 + l`
  (respectively `1 + l`) for `i = 1`.
- `leftTriple_flatten`, `rightTriple_flatten`: both flattened shapes equal
  `ofTriple a b c`.
- `leftTripleFactors x y z`, `rightTripleFactors x y z`: the families over the refined blocks,
  `(x, y)` on the first block and `z` on the second, respectively `x` on the first block and
  `(y, z)` on the second. `leftTripleFactors_flatten_heq`,
  `rightTripleFactors_flatten_heq`: the flattened families are heterogeneously equal to
  `blockTripleFamily x y z`. `leftTripleFactors_forall`, `rightTripleFactors_forall`: a
  predicate holding for `x`, `y` and `z` holds for every entry of these families.
- `blockPairFamily_rev_heq`: the pair family `(y, x)` on the shape `(b, a)` is heterogeneously
  equal to the pair family `(x, y)` read in reverse order on the reversed shape.

### Smooth representations

- `SmoothRep.IsSubrepresentation.of_iso_left`, `SmoothRep.IsQuotient.of_iso_left`: a
  representation isomorphic to a subrepresentation (quotient) of `B` is a subrepresentation
  (quotient) of `B`.
- `SmoothRep.isSubrepresentation_self`, `SmoothRep.isQuotient_self`: every representation is
  a subrepresentation and a quotient of itself.

### One block

- `KPOneBlockProductFor hn hA K H c D ε`: for every `m > 0`, every irreducible genuine `π` of
  the cover of `GL_m(F)` with central character `ω`, every comparison `μ` and every witness
  `τ` of `IsGenuineMetaplecticTensorProduct` for the one-term family `(π)` along the one-block
  shape at `ω`, the normalized induction of `τ` is isomorphic to `π`.
- `kpOneBlockProductFor_of_statement`: `KPOneBlockProductStatement` gives it for the
  Kazhdan–Patterson cocycles.
- `KPOneBlockProductFor.isKPInducedProduct_self`: given a comparison with trivial cochain for
  the one-block shape, an irreducible genuine `z` with central character `ω₃` is a product of
  the one-term family `(z)` at `ω₃`.

### Induction in stages

- `KPProductAssociativityFor.isKPInducedProduct`: let `C` be a nonempty block shape of `r`
  refined by nonempty shapes `S i`, `φ i l` irreducible factors over the refined blocks and
  `X i` irreducible factors over the blocks of `C`. Let `I i` be a product of `(φ i l)_l` along
  `S i` (at any character), `P` a product of `(X i)_i` along `C` and `Q` a product of the
  concatenated family along the flattened shape, both at `ω`. If every `X i` is a
  subrepresentation (quotient, isomorphic copy) of `I i`, then `P` is a subrepresentation
  (quotient, isomorphic copy) of `Q`.
- `KPProductAssociativityFor.leftTriple`: for irreducible `x, y, z` of ranks `a, b, d` and
  `s = a + b`, let `XY` be irreducible of rank `s`, `I₁` a product of `(x, y)` (at any
  character), `z` the product of the one-term family `(z)` at some `ω₃`, `P` a product of
  `(XY, z)` and `Q` a product of `(x, y, z)` along `ofTriple a b d`, both at `ω`. If `XY` is a
  subrepresentation (quotient, isomorphic copy) of `I₁`, then `P` is a subrepresentation
  (quotient, isomorphic copy) of `Q`.
- `KPProductAssociativityFor.rightTriple`: the same for `s = b + d`, a product `I₂` of
  `(y, z)`, an irreducible `YZ` of rank `s`, `x` the product of `(x)` at some `ω₀`, and `P` a
  product of `(x, YZ)`.

### Corollary 5.5

- `KPProductIrreducibilityCriterionFor hn hA K H c D ε`: the body of
  `KPProductIrreducibilityCriterionStatement` for one family. For irreducible factors `σᵢ`
  along a nonempty shape `B`, metaplectic tensor products `τ` of `(σᵢ)` along `B` and `τ'` of
  `(σ_{rev i})` along `B.reverse` for the same `ω`, and a nonzero representation `π` of finite
  length that is a subrepresentation of the induction of `τ` and a quotient of the induction
  of `τ'`: if `τ` has Jordan–Hölder multiplicity one in the normalized Jacquet module along `B`
  of the induction of `τ`, then `π` is irreducible.
- `IsKPProductJacquetMultiplicityOne B hB π ω`: every metaplectic tensor product `τ` of the
  family `π` for `ω` along `B` has Jordan–Hölder multiplicity one in the normalized Jacquet
  module along `B` of its normalized induction.
- `kpProductIrreducibilityCriterionFor`: `kpProductIrreducibilityCriterion` (Library proof of
  `KPProductIrreducibilityCriterionStatement`) gives it for the Kazhdan–Patterson cocycles.
- `KPProductIrreducibilityCriterionFor.pair`: two-factor form. Let `x, y` be irreducible, `P`
  a product of `(x, y)` and `Q` a product of `(y, x)`, both at `ω`, and assume
  `IsKPProductJacquetMultiplicityOne` for `(x, y)` along `ofPair a b` at `ω`. A nonzero
  representation of finite length that is a subrepresentation of `P` and a quotient of `Q` is
  irreducible.

## Proofs

`ofTriple` lists the sizes `![a, b, c]`; its positivity is checked block by block and its sum
by `Fin.sum_univ_three`. `ofPair_reverse` compares sizes block by block
(`BlockShape.ext_of_size`).

The flattened shapes are compared with `ofTriple` through `BlockShape.ext_of_size`: the
lengths agree by `leftTriple_flatten_length` (a sum of two block counts, `2 + 1` or
`1 + 2`), and for a block `k` of the flattened shape one writes `k` as
`finSigmaFinEquiv` of a refined block `(i, l)`, so that `leftTriple_flatten_val` (which holds
by `rfl`) fixes its position. After `fin_cases i` and `interval_cases l` the sizes agree by
`rfl`. The heterogeneous equalities of families follow the same pattern with
`Function.hfunext`. The `_forall` lemmas and `blockPairFamily_rev_heq` are checked entry by
entry.

The two `of_iso_left` lemmas compose the given injective (surjective) intertwiner with the
inverse (forward) map of the isomorphism. The `_self` lemmas use the identity.

`kpOneBlockProductFor_of_statement`, `kpProductIrreducibilityCriterionFor` are the Library
statements specialized to the given field, pairing and family.
`KPOneBlockProductFor.isKPInducedProduct_self` takes the witness of
`IsGenuineMetaplecticTensorProduct` for the one-block shape built from `z` itself
(`isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape`) and the isomorphism supplied by
`KPOneBlockProductFor`.

`KPProductAssociativityFor.isKPInducedProduct` chooses tensor witnesses for every `I i`, `P`
and `Q` and applies `KPProductAssociativityFor` to them. The conclusions for the witnesses are
transported to `P`, `Q` and the `X i` through the isomorphisms recorded in
`IsKPInducedProduct` (`IsSubrepresentation.trans_iso`, `IsQuotient.trans_iso` and the
`of_iso_left` lemmas).

For `leftTriple` with `s = a + b` literally (a private lemma), the refinement is
`leftTripleRefinement`, the refined factors are `leftTripleFactors x y z` and the outer
factors are `(XY, z)` with products `I₁` and the one-block product `z`. The product `Q` along
`ofTriple` is moved to the flattened shape by `IsKPInducedProduct.of_shape_eq` with
`leftTriple_flatten` and `leftTripleFactors_flatten_heq`, and
`KPProductAssociativityFor.isKPInducedProduct` applies; on the block of `z` the hypothesis is
`z ⊂ z`, `z ↞ z` or `z ≅ z`. The public `leftTriple` substitutes `s = a + b`. `rightTriple`
is symmetric.

`KPProductIrreducibilityCriterionFor.pair` extracts tensor witnesses `τ` for `P` and `τ'` for
`Q`, after moving `Q` to the reversed shape of `ofPair a b` with `ofPair_reverse` and
`blockPairFamily_rev_heq`. The hypotheses on `π` are transported to the inductions of `τ` and
`τ'` through the recorded isomorphisms, and `KPProductIrreducibilityCriterionFor` applies with
the multiplicity one supplied for `τ`.
