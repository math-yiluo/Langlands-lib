# Determinant twists of genuine multisegment realizations

This module shows how twisting by `χ ∘ det ∘ p` interacts with the products and
realizations of the multisegment classification for the Kazhdan–Patterson cover
`G_r` of `GL_r(F)`, where `σ = (K r).pointwiseMul (determinantTwist H c)`. Here
`χ : Fˣ →* ℂˣ` satisfies `χ a ^ n = 1` for all `a`, and `kpDeterminantTwist`
(from `KPWeakEquivalence`) is the corresponding twist functor on genuine smooth
representations. Kaplan, Lapid and Zou write the twist as `π ↦ π_χ` (§4.1, before
Definition 4.2, printed p. 1063). Weak equivalence (Definition 4.2, same page) is
equality up to such a twist. Remark 4.4 (printed p. 1064) says that `π · ω`
depends only on the restriction of `ω` to `Z(G_r)/Z_{r,sml}`. The declarations are
in the namespace `Langlands.KazhdanPatterson`.

## The twisted central character

`kpDeterminantTwistedCentralCharacter ω χ` is the character
`z ↦ χ(det(p z)) · ω z` of the centre of `G_r`. It is the product of `ω` with the
restriction to the centre of the determinant character `kpDeterminantCharacter`.
It is the character at which the twisted products and realizations below are
stated.

## Induced products

`kpDeterminantTwist_induced_product` takes the following data:

* a block shape `B` of `r` of positive length;
* genuine representations `π i` of the block covers;
* a comparison `m` of the block Levi cocycle with `σ`;
* a central character `ω`;
* a genuine Levi representation `τ` that is a metaplectic tensor product of the
  `π i` at `ω` (`IsGenuineMetaplecticTensorProduct`);
* `P` isomorphic to the normalized induction of `τ` (`kpNormalizedInduction`).

It gives a genuine Levi representation `τ'` that is a metaplectic tensor product
of the same `π i` at `kpDeterminantTwistedCentralCharacter ω χ`, such that the
twist of `P` by `χ ∘ det ∘ p` is isomorphic to the normalized induction of `τ'`.

Proof. Let `χ_G` be the smooth character `χ ∘ det ∘ p` of the ambient cover. It
is trivial on the determinant-power preimage, because `χ` has order dividing `n`.
Take `τ'` to be the twist of `τ` by `χ_G` (`coveredLeviDeterminantPowerTwist`).
`IsGenuineMetaplecticTensorProduct.determinantPowerTwist` shows that `τ'` is a
metaplectic tensor product of the same family at the twisted character. Elements
of the lifted unipotent radical have determinant one, so `χ_G` is trivial there.
Then `normalizedInductionTwistIso` identifies the normalized induction of the
twisted Levi representation with the twist of the induced representation.

## Products and realizations

Let `d` be an enumeration of a genuine multisegment (`KPMultisegmentOrdering`).
The following four statements carry a realization at `ω` to the twisted
realization at `kpDeterminantTwistedCentralCharacter ω χ`.

* `KPMultisegmentOrdering.IsSocleProduct.detTwist`: if `P` realizes the ordered
  product `ζ(m)_ω` of the segment socles along `d`, then the twist of `P`
  realizes the same product at the twisted character, with the same segment
  representations. In positive length this is
  `kpDeterminantTwist_induced_product` with `B = d.shape`. In length zero the
  twist has the same one-dimensional carrier and the centre acts by the twisted
  character.
* `KPMultisegmentOrdering.IsCosocleProduct.detTwist`: the same statement for the
  ordered product `λ(m)_ω` of the segment heads.
* `KPMultisegmentOrdering.IsZelevinskySocle.detTwist`: if `Z` realizes `Z(m)_ω`
  along `d`, then the twist of `Z` realizes `Z(m)` at the twisted character. The
  twisted socle product has the twisted representation as its irreducible socle
  (`Classification.isIrreducibleSocle_twist_iff`).
* `KPMultisegmentOrdering.IsLanglandsHead.detTwist`: the same statement for
  `L(m)_ω` and the irreducible head
  (`Classification.isIrreducibleHead_twist_iff`).

## Aligning central characters

`exists_kpDeterminantTwist_of_smallCenter_agreement` has the following
hypotheses:

* `B` is a block shape of `r` and `0 < r`;
* on the diagonal torus, `σ` is the torus pairing `torusPairing H c`;
* `H` is skew-symmetric, `H b a = (H a b)⁻¹`;
* `a` pairs trivially with every `b` under `H` exactly when `a` is an `n`-th
  power;
* two characters `ω` and `ω'` of the centre agree on the central elements in the
  preimage of the determinant-power Levi of `B` (`powerLeviPreimage B n σ`).

The conclusion is that there is `η : Fˣ →* ℂˣ` with `η a ^ n = 1` for all `a` and
`kpDeterminantTwistedCentralCharacter ω η = ω'`. This is the form of Remark 4.4
used here: central characters that agree on the small centre differ by a
determinant twist of order dividing `n`.

Proof. `exists_smoothCharacter_extend_center_of_powerLevi`, applied to `ω' / ω`,
gives a smooth character of the cover extending it that is trivial on the
determinant-power preimage. The kernel of the surjection `det ∘ p` is contained in
that preimage, so the character factors through `det ∘ p` as a character `η` of
`Fˣ`. For every `a`, `a ^ n` is an `n`-th power, so `η a ^ n = 1`. Evaluating at
central elements gives `η(det(p z)) · ω z = ω' z`.

## From isomorphism classes to weak classes

`kpMultisegment_weakClassification_of_isomorphism` is a formal reduction. It
takes a relation `R d ω X` ("`X` realizes the multisegment of `d` at `ω`") with
the following three properties:

* isomorphism criterion: if `R d ω X` and `R d' ω' X'`, then `X ≅ X'` exactly
  when the multisegments of `d` and `d'` are weakly equivalent and `ω = ω'`;
* twist transport: if `R d ω X`, then
  `R d (kpDeterminantTwistedCentralCharacter ω η) (X_η)` for every `η` of order
  dividing `n`;
* alignment: if `R d ω X` and `R d' ω' X'` with weakly equivalent multisegments,
  then some `η` of order dividing `n` satisfies
  `kpDeterminantTwistedCentralCharacter ω η = ω'`.

Then, for `R d ω X` and `R d' ω' X'`, `X` and `X'` are weakly equivalent
(`IsKPWeaklyEquivalent`) exactly when the multisegments are weakly equivalent.

Proof. If `X_η ≅ X'`, then applying the isomorphism criterion to the transported
realization `X_η` gives weak equivalence of the multisegments. Conversely, the
alignment gives `η` with the twisted character equal to `ω'`, and the
isomorphism criterion applied to `X_η` and `X'` gives `X_η ≅ X'`.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087. §4.1 and Definition 4.2, printed p. 1063;
Remark 4.4, printed p. 1064; Theorem 7.5, printed p. 1084. In Theorem 7.5 the
isomorphism criterion `Z(m)_ω ≃ Z(m')_ω' ⇔ m ∼ m' and ω = ω'` precedes the
statement that the classification induces a bijection of weak equivalence
classes. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
