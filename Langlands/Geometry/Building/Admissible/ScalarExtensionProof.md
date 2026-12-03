# The finite Galois scalar-extension embedding over the maximal unramified field

`Langlands.Geometry.Building.galoisScalarExtension` proves
`GaloisScalarExtensionStatement`. The proof identifies the source apartment
`A(S)` with the Galois-fixed points of `A(T_ℓ)` and uses this identification
to construct the map of reduced buildings.

## Apartment comparison

Over `K = F^ur`, Steinberg's theorem gives quasi-splitness, so the maximal
torus `T` containing `S` represents the centralizer of `S`. Henselianity and
surjectivity make the normalized valuation of `ℓ` invariant under Galois
automorphisms. The normalized order of `ℓ` restricts to `e` times the order
of `K`. The `ScalarExtension.Rescale` module scales the upstairs apartment
by `1/e`, so its order agrees with the order of `K` on base units.

Restrict a Galois-fixed point first to the base-changed torus `S_ℓ`, then to
the rational points over `K`. `ScalarExtension.FixedRestriction` places
the resulting valuation in the given class of `A(S)`. Restriction is
injective on the rescaled fixed points by
`KPApartmentData.eq_of_torusFieldRestricted_eq`, and positive rescaling is
injective. Split apartment stability and the finite affine fixed-point
lemma give one fixed point upstairs. Translating it by `e` times a
descended cocharacter keeps it fixed and translates its restriction by
the original base cocharacter. Since these translations reach every
point of `A(S)`, restriction is surjective.

The inverse is the desired apartment map. Its affine direction is
`e • scalarExtensionDirection ℓ s` by functoriality of lattice base change.
Restriction also intertwines normalizer actions, so the inverse is
equivariant for the source normalizer acting through scalar extension.
Section 7.9.2 constructs the apartment map using the Chevalley valuations
of a pinning. Inverting fixed-point restriction characterizes the map in
terms of the supplied apartment classes.

## Passage to the reduced building

At each source apartment point, the depth-zero root filtrations map into
the sharp fixer of its rescaled image. Rescaling preserves the sharp
fixer of a point. Taking the join of the root fixers gives the inclusion
required by `ApartmentQuotient.lift`, which extends the apartment map to a
`G(K)`-equivariant building map. Both the inverse of restriction and the
upstairs apartment chart are injective. The common-apartments theorem
then gives global injectivity by comparing two points inside a common
translated source apartment.

For uniqueness, the apartment component of any competing building map
commutes with the normalizer, by equivariance and injectivity of the
upstairs chart. Composing that component with restriction gives an
endomorphism of `A(S)` commuting with translations and the normalizer.
Translation covariance makes this endomorphism a translation by a
single offset. A rank-one normalizer representative sends each
relative root to its negative, so normalizer covariance forces every
root to vanish on the offset. The offset is zero in the reduced
translation space. Thus the apartment maps coincide, and equivariance
determines the map on every translated apartment.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
See §7.9.2 and Remark 7.9.3 (printed p. 275 / PDF p. 306),
Proposition 7.6.3 for passage to the quotient, §§6.1–6.3 for the valuation
and apartment comparison, and Theorem 2.3.3(2) for quasi-splitness.
The reduced translation space follows §6.1(c) and Definition 6.1.27
as amended on PDF p. 32 of the authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
