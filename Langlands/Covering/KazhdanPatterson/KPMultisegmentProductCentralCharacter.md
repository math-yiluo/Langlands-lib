# Central characters of genuine ordered products and their constituents

This module works with the Kazhdan–Patterson cover `G_r` of `GL_r(F)` given by the
cocycle `σ = (K r).pointwiseMul (determinantTwist H c)`, with coefficients the
`n`-th roots of unity and the local splitting topology `(D r).topology`. For a
character `ω` of the centre of `G_r`, `HasScalarCharacter P.obj.representation
(Subgroup.center G).subtype ω` says that every central element `z` acts on the
genuine representation `P` by the scalar `ω z`. The declarations are in the
namespace `Langlands.KazhdanPatterson`.

## Normalized induction

`kpInduced_hasCentralCharacter` takes the following data:

* a block shape `B` of `r` and a character `ω` of the centre of `G_r`;
* a genuine representation `τ` of the Levi preimage of `B` on which every central
  element `z` of `G_r`, viewed in the Levi preimage, acts by `ω z`;
* a genuine representation `P` isomorphic to the normalized induction of `τ`
  (`kpNormalizedInduction`).

It concludes that the centre of `G_r` acts on `P` through `ω`.

Proof. The Library theorem `kpNormalizedInduction_hasCentralCharacter` (in
`CoverParabolicCentralCharacter`) gives the scalar action on the normalized
induction itself. An isomorphism `P ≅ Ind τ` gives an injective intertwining
map from `P`, and `HasScalarCharacter.of_injective` pulls the scalar action
back along it.

## Products and realizations

Let `d` be an enumeration of a genuine multisegment of degree `r`
(`KPMultisegmentOrdering`).

* `KPMultisegmentOrdering.IsSocleProduct.hasCentralCharacter`: if `P` realizes
  the ordered product of the representations `Z(Δᵢ)` along `d` at `ω`
  (`IsSocleProduct`), the centre acts on `P` through `ω`. In positive length,
  `P` is isomorphic to the normalized induction of a metaplectic tensor product
  at `ω`. That tensor product acts by `ω` on central elements, by the definition
  of `IsGenuineMetaplecticTensorProduct`, so `kpInduced_hasCentralCharacter`
  applies. In length zero the scalar action is part of the definition of the
  product.
* `KPMultisegmentOrdering.IsCosocleProduct.hasCentralCharacter`: the same
  statement for the ordered product of the representations `L(Δᵢ)`, with the
  same proof.
* `KPMultisegmentOrdering.IsZelevinskySocle.hasCentralCharacter`: if `P`
  realizes `Z(m)_ω` along `d`, the centre acts on `P` through `ω`. `P` is the
  irreducible socle of a socle product `Q`, so it comes with an injective
  intertwining map into `Q`, and `HasScalarCharacter.of_injective` transports
  the action of the first item.
* `KPMultisegmentOrdering.IsLanglandsHead.hasCentralCharacter`: if `P` realizes
  `L(m)_ω` along `d`, the centre acts on `P` through `ω`. Here `P` is the
  irreducible head of a cosocle product, and `HasScalarCharacter.of_surjective`
  passes the action along the quotient map.

## Isomorphic realizations

`KPMultisegmentOrdering.IsZelevinskySocle.centralCharacter_eq_of_iso` states that
if `P` realizes `Z(m)_ω` along `d`, `P'` realizes `Z(m')_ω'` along `d'`, and
`P ≅ P'`, then `ω = ω'`.
`KPMultisegmentOrdering.IsLanglandsHead.centralCharacter_eq_of_iso` is the same
statement for `L(m)_ω` and `L(m')_ω'`.

Proof. Both realizations are irreducible by definition, so `P` has a nonzero
vector `v`. The isomorphism transports the action of `ω'` on `P'` to an action on
`P`. Then `ω z • v = ω' z • v` for every central `z`, and since `v ≠ 0` the
scalars agree. The private lemma `centralCharacter_eq_of_iso_of_isIrreducible`
carries out this comparison.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087. The Bernstein–Zelevinsky product
`(π_1 × ⋯ × π_k)_ω` is defined in §5.2 (printed p. 1069) as the normalized
induction of the metaplectic tensor product `(π_1 ⊗ ⋯ ⊗ π_k)_ω`, an object of
the category `M_ω(G_r)` of representations on which the centre acts by `ω`.
Theorem 7.5 (printed p. 1084) defines `ζ(m)_ω`, `λ(m)_ω`, `Z(m)_ω` and `L(m)_ω`
for a compatible `ω`. Its isomorphism criterion
`Z(m)_ω ≃ Z(m')_ω' ⇔ m ∼ m' and ω = ω'` includes equality of the characters.
This module proves that equality from the isomorphism, and the scalar actions
that the paper's notation `M_ω(G_r)` presupposes.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
