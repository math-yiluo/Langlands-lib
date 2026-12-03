# Restriction of a fixed split apartment point

`KPApartmentData.torusFieldRestricted_mem_of_galoisFixed` identifies a point of
an integer-valued apartment from a Galois-fixed point of a split apartment
whose field order restricts to the given integer order. The maximal torus
being split represents the centralizer of the maximal split torus over the
base field.

The proof uses the original-point shifts of
`torusFieldOriginalPointShifts_of_galoisFixed`. For the opposite-pair axiom it
uses `torusFieldRestrictedRootFunctionFamily_opposite_of_two_mem` at
multipliable roots and `torusFieldRestrictedRootFunctionFamily_opposite_of_two_not_mem`
at the other roots. Together with the restriction of the field order these
give a valuation and a normalizer-stable apartment class containing the
restricted point. The torus-and-field restriction is centralizer compatible.
Transport of this compatibility to the supplied centralizer datum and
`IntegerValuation.IsOmegaCompatible.eq_of_isMaximalSplitTorus` identify the
constructed class with the supplied one.

The normalizer covariance formula first uses
`torusRestrictedRootFunctionFamily_normalizer_smul`. Transport through the
base-changed factorization of the split torus then permits application of
`RootFunctionFamily.fieldRestrict_normalizer`.

This applies the descent argument in `QuasiSplitApartmentAssembly` to a
specified fixed point. Its mathematical inputs are the root-valuation axioms,
quasi-split descent and uniqueness of compatible valuation classes in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
See Definition 6.1.2, §§6.2–6.3 and Proposition 6.2.6. Membership of the
restricted point gives the inverse apartment construction for §7.9.2
(printed p. 275 / PDF p. 306).
