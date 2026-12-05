# Exchanging the factors of a product of two genuine representations

Kaplan, Lapid and Zou prove the irreducibility part of Proposition 7.4 (products of two
segment representations, printed p. 1083) by following Lapid and Mínguez, *On parabolic
induction on inner forms of the general linear group over a non-archimedean local field*
(Selecta Math. 22 (2016)), Appendix A, Lemma A.7. The induction step of that lemma has the
following shape. Let `ρ, Y, π₁, π₂` be irreducible with `π₁ ↪ ρ × Y` and `Y × ρ ↠ π₁`, and
suppose `ρ × π₂` and `Y × π₂` are irreducible and isomorphic to `π₂ × ρ` and `π₂ × Y`. Then
`π₁ × π₂` and `π₂ × π₁` are subrepresentations of `ρ × (Y × π₂)` and quotients of
`(Y × π₂) × ρ`, and if `ρ ⊗ (Y × π₂)` occurs with multiplicity one in the Jacquet module of
`ρ × (Y × π₂)`, the irreducibility criterion of Kaplan, Lapid and Zou, Corollary 5.5
(printed p. 1070), makes both products irreducible, and they are isomorphic.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

This module proves that step (`KPProductCalculus.exchange`) for products in the sense of
`IsKPInducedProduct` (module `KPInducedProduct`) with irreducible factors, which are the
source's products `(π₁ × ⋯ × πₖ)_ω` at a compatible character `ω`. The multiplicity one is a
hypothesis of the theorem.

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a
local split extension and `ε` is a faithful character of `rootsOfUnity n F`. In this page
`x × y` with a central character `ω` means a representation `P` with
`IsKPInducedProduct … (BlockShape.ofPair a b …) … (blockPairFamily … x y) ω P`, and similarly
for three factors along `BlockShape.ofTriple` (module `KPTripleProducts`).

## Declarations

- `KPProductCalculus hn hA K H c D ε` (a structure of propositions): the facts about the
  family used to compute with products:
  - `assoc`: `KPProductAssociativityFor` (induction in stages);
  - `oneBlockProduct`: `KPOneBlockProductFor` (induction along one block);
  - `criterion`: `KPProductIrreducibilityCriterionFor` (Corollary 5.5);
  - `skew`: `H b a = (H a b)⁻¹`; `radical`: `H a` is trivial exactly when `a` is an `n`-th
    power;
  - `torus`: on diagonal matrices `t, v` of `GL_s(F)` the twisted cocycle equals
    `torusPairing H c t v`;
  - `mapData`: for every block shape `B` of positive rank there is a comparison between
    `blockLeviCocycle B (fun i => K (B.size i)) H c` and the cocycle of rank `r` along the
    Levi embedding with trivial cochain.
- `kpProductCalculus`: the Kazhdan–Patterson cocycles `steinbergKPCocycle (hc s) (ψ s) n hn hA
  H 0`, twisted by `c`, satisfy `KPProductCalculus`, given `KPProductAssociativityStatement`
  and `KPOneBlockProductStatement` (with `H` the Hilbert pairing or its inverse).
- `IsKPInducedProduct.hasFiniteLength`: a product has finite length.
- `IsKPInducedProduct.nontrivial`: a product in positive rank is nonzero.
- `IsKPInducedProduct.kpScalarPowerValue_of_isSubrepresentation`,
  `IsKPInducedProduct.kpScalarPowerValue_of_isQuotient`: on an irreducible subrepresentation
  (quotient) `V` of a product at `ω`, the lift of `a ^ n I` acts by the value of `ω` at
  `scalarPowerLift … n a` (`kpScalarPowerValue V a` is this scalar).
- `prod_kpBlockScalar_ofPair`, `prod_kpBlockScalar_ofTriple`: the product of the block scalars
  of a pair (triple) family is the product of the `kpScalarPowerValue` of its entries.
- `blockPairFamily_isIrreducible` from `KPSegmentSplitCompatibility` and `blockTripleFamily_isIrreducible`: the entries of a pair
  (triple) family of irreducible representations are irreducible.
- `KPProductCalculus.exists_isKPInducedProduct`: a product of irreducible factors along `B`
  exists at every genuine `ω` whose value at the lift of `a ^ n I` is the product of the block
  scalars, for all `a`.
- `KPProductCalculus.exists_oneBlock_self`: an irreducible genuine `z` is the product of the
  one-term family `(z)` along the one-block shape at some character.
- `KPProductCalculus.pair_scalar`: if `P` is a product of irreducible `x, y` at `ω`, then `ω`
  is genuine and its value at the lift of `z ^ n I` is
  `kpScalarPowerValue x z * kpScalarPowerValue y z`.
- `KPProductCalculus.exists_pair`, `KPProductCalculus.exists_triple`: a product of two (three)
  irreducible factors exists at every genuine `ω` with these scalar values.
- `KPProductCalculus.exchange`: let `ρ, Y, π₂` be irreducible of ranks `p, q, t > 0`, let
  `π₁` be irreducible of rank `s₁ = p + q`, a subrepresentation of a product `I₁` of `(ρ, Y)`
  and a quotient of a product `I₁'` of `(Y, ρ)` (at any characters). Let `W` (rank
  `s₂ = p + t`) be irreducible and a product of `(ρ, π₂)` and of `(π₂, ρ)` at the same
  character, and `X` (rank `s₃ = q + t`) irreducible and a product of `(Y, π₂)` and of
  `(π₂, Y)` at the same character. Let `P₁₂` be a product of `(π₁, π₂)` and `P₂₁` a product of
  `(π₂, π₁)`, both at `ω`, and assume `IsKPProductJacquetMultiplicityOne` for `(ρ, X)` along
  `ofPair p s₃` at `ω`. Then `P₁₂` and `P₂₁` are irreducible and `P₁₂ ≅ P₂₁`. The ranks enter
  through the equations `p + q = s₁ = q + p`, `p + t = s₂ = t + p`, `q + t = s₃ = t + q` and
  `s₁ + t = N = t + s₁`.

## Proofs

`kpProductCalculus` takes `assoc`, `oneBlockProduct` and `criterion` from the bridges
`kpProductAssociativityFor_of_statement`, `kpOneBlockProductFor_of_statement` and
`kpProductIrreducibilityCriterionFor`, the pairing facts from `kpHilbertPairing_skew` and
`kpHilbertPairing_radical`, the torus law from `kpHilbertFamily_diag`, and the comparisons
from `kpHilbertFamilyBlockMapData`, whose cochain is trivial by definition.

`hasFiniteLength`: the normalized induction of an irreducible witness has finite length
(`kpParabolic_normalizedInduction_hasFiniteLength`, through
`trivialRadicalNormalizedInductionIso`, using that the modulus of the unipotent radical is
trivial on its compact subgroups, `isUnimodularModulus_of_isLimitOfCompactSubgroups`), and
finite length passes along the isomorphism of the definition. `nontrivial`: the witness is
nonzero because it is irreducible, so its induction is nonzero
(`kpNormalizedInduction_nontrivial`), and the isomorphism transports this.

The two `kpScalarPowerValue` lemmas pull the central character `ω` of the product
(`IsKPInducedProduct.hasScalarCharacter`) back along the injective map from `V`, or push it
along the surjective map onto `V` (`HasScalarCharacter.of_injective`, `.of_surjective`), and
apply `kpScalarPowerValue_eq_character`. The product formulas are `Fin.prod_univ_two` and
`Fin.prod_univ_three`.

`exists_isKPInducedProduct` is `IsKPInducedProduct.exists_of_blockScalar` with a comparison
from `mapData`. `exists_oneBlock_self` takes a central character of `z`
(`exists_centralCharacter_of_irreducible_localCover`) and applies
`KPOneBlockProductFor.isKPInducedProduct_self`. `pair_scalar` is `IsKPInducedProduct.blockScalar`
followed by `prod_kpBlockScalar_ofPair`, and `exists_pair`, `exists_triple` are
`exists_isKPInducedProduct` with the product formulas.

`exchange`. First, `ω` is genuine with scalar values `v(π₁) v(π₂)` (`pair_scalar` for `P₁₂`),
`v(π₁) = v(ρ) v(Y)` because `π₁ ⊂ I₁`, and likewise `v(W) = v(ρ) v(π₂)` and
`v(X) = v(Y) v(π₂)`, where `v` denotes `kpScalarPowerValue`. Hence products at `ω` exist for
all six orderings of `(ρ, Y, π₂)` along three-block shapes and for `R = ρ × X`, `R' = X × ρ`,
`Y × W` and `W × Y` (`exists_triple`, `exists_pair`), and `ρ`, `Y`, `π₂` are their own
one-block products (`exists_oneBlock_self`). Twelve applications of
`KPProductAssociativityFor.leftTriple` and `.rightTriple` give:

1. `P₁₂ ⊂ ρ × Y × π₂` (from `π₁ ⊂ I₁`), and `R ≅ ρ × Y × π₂` (from `X ≅ X` as a product of
   `(Y, π₂)`), so `P₁₂ ⊂ R`;
2. `Y × ρ × π₂ ↠ P₁₂` (from `I₁' ↠ π₁`), and
   `Y × ρ × π₂ ≅ Y × W ≅ Y × π₂ × ρ ≅ X × ρ = R'` (from `W` as a product of `(ρ, π₂)` and of
   `(π₂, ρ)`, then `X` as a product of `(Y, π₂)`), so `R' ↠ P₁₂`;
3. `P₂₁ ⊂ π₂ × ρ × Y` (from `π₁ ⊂ I₁`), and
   `π₂ × ρ × Y ≅ W × Y ≅ ρ × π₂ × Y ≅ ρ × X = R` (from `W` twice, then `X` as a product of
   `(π₂, Y)`), so `P₂₁ ⊂ R`;
4. `π₂ × Y × ρ ↠ P₂₁` (from `I₁' ↠ π₁`), and `R' ≅ π₂ × Y × ρ` (from `X` as a product of
   `(π₂, Y)`), so `R' ↠ P₂₁`.

`P₁₂` and `P₂₁` are nonzero and of finite length, so
`KPProductIrreducibilityCriterionFor.pair` for `(ρ, X)`, with the assumed multiplicity one,
shows that both are irreducible. Finally `kpNormalizedInduction_socle_of_jacquetMultiplicityOne`,
applied to a tensor witness of `R` and the same multiplicity one, says that the induction has
a unique irreducible subrepresentation up to isomorphism; `P₁₂` and `P₂₁` are irreducible
subrepresentations of it, so they are isomorphic, and the isomorphism of underlying smooth
representations lifts to the category of genuine representations (`ObjectProperty.isoMk`).
