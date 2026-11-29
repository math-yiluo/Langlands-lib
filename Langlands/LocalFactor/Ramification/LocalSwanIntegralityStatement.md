# Integrality of the Swan conductor of finite inertia over a local field

This module states `Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement`, in
the universes `uK`, `uL`, `uV` of the base field, the extension and the representation space.

## Statement

Let `K` be a nonarchimedean local field (`IsNonarchimedeanLocalField K`, of either
characteristic) and `L` a finite extension of `K`, with the Library's finite-level structure
`localTopologicalData K L` (of `Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite`,
built by `LocalField.canonicalTopologicalData` from the unique extension to `L` of the norm
of `K`). Let `I` be the
inertia group `inertia (localTopologicalData K L) K`: the kernel of the action of
`L ≃ₐ[K] L` on the residue field of `L`. For every finite-dimensional complex vector space
`V` and every representation `ρ : Representation ℂ I V`, the Swan conductor
`inertiaSwanConductor (localTopologicalData K L) K ρ` is a natural number.

The Swan conductor is the Library's expression
`∑_{i ≥ 1} (|I_i| / |I_0|) · codim V^{I_i}`, where `I_i` are the lower ramification groups of
the action of `I` on the integers of `L` and `I_0 = I` (`Langlands.Ramification.swanConductor`
in `Langlands.LocalFactor.Ramification.Conductor`).

## Source

Serre, *Local Fields*, VI §2, Theorem 1′, p. 99, and Corollary 1′, pp. 100–101: for a finite
Galois extension with group `G`, the Artin conductor
`f(χ) = ∑_{i ≥ 0} (g_i / g_0) · codim V^{G_i}` of every complex character `χ` of `G` is a
natural number. The statement here is the corresponding assertion for the inertia group. The
group `I` is the Galois group of `L` over its fixed field `L^I`, and its lower groups for the
integers of `L` are those of `L / L^I`; `L / L^I` is totally ramified (its residue extension
is trivial, the residue fields being finite). Serre's theorem for `L / L^I` makes the Artin
expression of `ρ` a natural number, and the Swan expression is this number minus
`codim V^{I}` (`inertiaArtinConductor_eq_tame_add_swan` in
`Langlands.LocalFactor.Ramification.LocalGalois`), a natural number because the Swan
expression is nonnegative.

No Galois hypothesis on `L / K` is made: the statement concerns the inertia subgroup of the
automorphism group `L ≃ₐ[K] L`, whatever that group is.

## Relation to the Library

For `p`-adic fields the corresponding assertion, on the Library's `p`-adic finite-level
structure, is `Langlands.Ramification.Padic.exists_nat_inertiaSwanConductor`
(`Langlands.LocalFactor.Ramification.ArtinExponent`). This module states the assertion for all
nonarchimedean local fields and does not prove it. The Hasse–Arf divisibility on which
Serre's proof rests, for abelian groups acting on the integers, is
`Langlands.Ramification.hasseArfChain_lowerGroup_of_isMulCommutative`.

## Declarations used

The module imports `Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite`. It uses
`localTopologicalData`, `inertia` and `inertiaSwanConductor` of
`Langlands.LocalFactor.Ramification.LocalGalois`. The statement depends at most on `propext`,
`Classical.choice` and `Quot.sound`.
