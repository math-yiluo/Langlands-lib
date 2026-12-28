# Torus variations and the annihilator of the Kottwitz group

The module `Langlands.Stabilization.Elliptic.TorusVariationProof` proves
`torusVariation : TorusVariationStatement`. The statement is defined in
`Langlands.Stabilization.Elliptic.TorusVariation`.

Assume the global Tate–Nakayama hypothesis `GlobalTorusTateNakayamaStatement`.
Let `T` be the elliptic maximal torus of a choice `a`, and let `T₁` be its preimage in the
simply connected cover of the derived group. Then a class `y` in
`H¹(F, T₁(F̄ ⊗ 𝔸)/T₁(F̄))` is a *torus variation* (`IsTorusVariation`) exactly when it pairs
trivially with every element of the Kottwitz group `kottwitzGroup a`. A torus variation is the
image of an adelic cocycle of `T₁` that becomes a coboundary in `T`. The statement is the
annihilator computation in Kottwitz, *Stable trace formula: elliptic singular terms*, Math.
Ann. 275 (1986), proof of Theorem 6.6. Kottwitz uses Lemma 2.4, Corollary 2.5 and
Proposition 2.6 on pp. 376–377.

The intermediate theorem `torusVariation_of_localization` reduces the calculation to two
results about adelic cocycles.

- `AdelicTorusLocalizationStatement` is the direct-sum description of adelic torus cohomology
  in Kottwitz (1986), §2.3. The finite components of an adelic cocycle are trivial almost
  everywhere. A cocycle all of whose local components are trivial is a coboundary. Every
  finitely supported family of local classes is the family of components of an adelic
  cocycle.
- `AdelicTorusLocalCompatibilityStatement` is Kottwitz (1986), Corollary 2.5, for tori. It
  gives bijective local pairings `eF T v` and `eR T w` at the finite and real places. These
  pairings are natural in the torus (`IsNaturalLocalPairing`). Evaluated on the image of an
  adelic class, the normalized global isomorphism is the product of the local pairings of the
  class's components.

## The proof

Throughout, `i : T₁ → T` is the homomorphism `a.scToTorus`. For a decomposition
homomorphism `d`, `liftableAt a d` consists of the Galois-fixed characters `κ` of
`X_*(T₁)` that are pullbacks along `X_*(i)` of characters of `X_*(T)` fixed by the
decomposition group.

### Local facts (section `Local`)

- `localCocycle` and `localClass` give the component of an adelic cocycle at a place.
  `IsLocalComponent.eq` shows that this component is the only class with the defining
  property of `IsLocalComponent`.
- `localClass_eq_one` shows that the component of a coboundary is trivial.
- `localMap f` is the map `H¹(F_v, T) → H¹(F_v, U)` induced by a homomorphism of tori `f`.
- `localClass_map` shows that the components of `f ∘ b` are the images of the components
  of `b`. This uses `localPoint_map` and `affinePointsTarget_conjugate`: the map on points
  commutes with the localization maps and with Galois conjugation.

### Lattice facts (section `Lifting`)

Let `M₁ → M` be an injective equivariant map of lattices. Assume that `M` is free and that
the group acts on `M` through a finite quotient.

- `exists_fixed_lift` shows that a fixed character of `M₁` in the identity component extends
  to a fixed character of `M`. By `component_eq_one_iff`, such a character is trivial on the
  elements of `M₁` that every invariant integral form kills. Let `P ⊆ M` be the subgroup
  killed by every invariant integral form on `M`. `invariant_zero_of_map` shows, by summing
  over the finite quotient, that an element of `M₁` with image in `P` is killed by every
  invariant integral form on `M₁`. So the character factors through the image of `M₁` in
  `M/P`. It extends to `M/P` because `ℂˣ` is divisible (Baer's criterion). The extension is
  fixed because `σ y - y` lies in `P` for every `y ∈ M`.
- `mem_of_forall_character` and `exists_eval` are finite abelian duality with values in `ℂˣ`.
  An element killed by every character that kills a subgroup lies in that subgroup. Every
  character of the dual group is evaluation at an element.

### Forward direction (section `Forward`)

`hasAdelicTorusValue_of_isTorusVariation` proves that a torus variation pairs trivially with
the Kottwitz group. Write `y` as the class of `b`, where `i ∘ b` is the coboundary of `t`.
By the product formula, the global pairing of `y` with `κ` is a product of local pairings of
the components of `b`. `localPairing_eq_one` shows that each factor is trivial. At the place,
`κ` lifts to a character `λ` of `X_*(T)`. Naturality of the local pairing along `i` turns the
factor into the pairing of `λ` with the component of `i ∘ b`. That component is trivial
because `i ∘ b` is a coboundary.

### Converse direction (sections `Converse`, `Variation`, `Pairing`, `Main`)

- `variationSubgroup a` is the subgroup of torus variations. The data `t`, `b` and the
  cocycle are multiplied and inverted pointwise.
- `exists_variation` starts from a finitely supported family of local classes of `T₁` whose
  images in `T` are trivial. The localization statement for `T₁` realizes the family as the
  components of an adelic cocycle `b`. The components of `i ∘ b` are trivial by
  `localClass_map`. The localization statement for `T` then makes `i ∘ b` a coboundary, so
  the class of `b` is a torus variation.
- `ProductFormula` is the product formula of the compatibility statement for one torus and
  one global isomorphism. Suppose `κ` pairs trivially with all torus variations, and let `c`
  be a local class of `T₁` with trivial image in `T`. `finitePairing_eq_one` and
  `realPairing_eq_one` show that `κ` pairs trivially with `c`. Apply `exists_variation` to
  the family that is `c` at one place and trivial elsewhere. The product formula reduces the
  global pairing to the local one.
- `mem_liftableAt` is the local liftability criterion. Suppose the restriction of `κ` pairs
  trivially with every local class of `T₁` that dies in `T`. Then `κ ∈ liftableAt`.
  `localComponent_mem_range` uses bijectivity of the local pairings for `T₁` and `T`,
  naturality along `i` and `mem_of_forall_character` on the finite local component group of
  `T₁`. It shows that the component of the restriction of `κ` is the component of the
  restriction of some `λ`, where `λ` is a locally fixed character of `X_*(T)`.
  `mem_liftableAt_of_component` applies `exists_fixed_lift` to the quotient of `κ` by the
  restriction of `λ`. That quotient lies in the identity component. The coroot map
  `X_*(T₁) → X_*(T)` is injective and equivariant (`corootMap_comp`). The local Galois action
  on `X_*(T)` factors through a finite quotient (`finite_quotient_ker`), because its kernel
  is open and the local Galois group is compact.
- `isTorusVariation_of_hasAdelicTorusValue` proves the converse. Let `y` pair trivially with
  the Kottwitz group. `H¹(F, T₁(F̄ ⊗ 𝔸)/T₁(F̄))` is finite by the global hypothesis, so
  `mem_of_forall_character` applies to `variationSubgroup a`. Let `χ` be a character that
  is trivial on the variations. Composed with the inverse of the global isomorphism, `χ` is
  evaluation at the component of some fixed character `κ` (`exists_eval`). Then `κ` pairs
  trivially with all variations. By `finitePairing_eq_one`, `realPairing_eq_one` and
  `mem_liftableAt`, `κ` lies in `liftableAt` at every finite and every real place, so it
  lies in the Kottwitz group. Hence `χ y`, the pairing of `y` with `κ`, is trivial.

`torusVariation_of_localization` combines the two directions. Finally, `torusVariation`
applies this theorem to `adelicTorusLocalization` from
`Langlands.Stabilization.Elliptic.AdelicTorusLocalizationProof` and
`adelicTorusLocalCompatibility` from
`Langlands.Stabilization.Elliptic.AdelicTorusLocalCompatibilityProof`.

The ellipticity, connected-reductive and simply-connected hypotheses of
`TorusVariationStatement` are not used. The finiteness they would supply comes from the
global hypothesis and from `componentDuality`.
