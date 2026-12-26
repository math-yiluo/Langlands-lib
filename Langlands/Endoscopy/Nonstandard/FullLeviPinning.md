# Coordinates of a Galois-stable pinning in the based datum of a rational chamber

The module `Langlands.Endoscopy.Nonstandard.FullLeviPinning` (namespace
`Langlands.Endoscopy.Weighted.FullLevi`) compares the pinning of a pinned group
with a second pinning over the separable closure `Ω` of `F`, and turns the
comparison into Levi coordinates at the full set of simple roots.

## Levi coordinates from an isomorphism of root data

`leviCoordinates p E` takes a split pinning `p` of a group over `Ω` and an
isomorphism `E` of root pairings from the root datum of a based datum `D` to
the root datum of `p`. Its weight map is the weight equivalence of `E`, its
index map is the inverse index equivalence of `E` read on `Set.univ`, and the
root and pairing conditions follow from the compatibility of `E` with roots
and coroots. `leviCoordinates_weight` records that the weight map sends `χ` to
`E.weightMap χ` (by `rfl`).

## Coordinates of a Galois-stable pinning

`exists_compatibleCoordinates` takes

- a pinning `P` of `G` over `K` whose ordinary Galois action is its star
  action (a rational chamber);
- a finite group `Γ` with an unramified quotient `π` of the Galois group of
  `Ω/F` and an action `ρ` of `Γ` on the based datum of `P`, such that
  `ρ (π τ)` is the Galois action of `P` at the automorphism of `K` obtained
  from `τ` through `φ : Ω ≃ₐ[F] K`;
- a pinning `Q` of `G` over `Ω` preserved by every Galois automorphism.

It produces a point `g` of `G` over `Ω`, an isomorphism `t` from the torus of
the lifted pinning `sepPin φ P` (`Langlands.Endoscopy.Weighted.SplittingFieldLift`)
to the torus of `Q`, and an isomorphism of root data `E` from the datum of `P`
to that of `Q`, such that

- conjugation by `g` carries the torus inclusion of `sepPin φ P` to that of
  `Q` composed with `t`;
- `E` sends each character `χ` to the character of `Q` obtained from
  `(sepDatum φ P).weightMap χ` by `t`;
- the Levi coordinates `leviCoordinates Q E` are compatible with `π` and `ρ`
  (`RationalKostant.Compatible`).

Proof: `StarActionIndependence.starActionIndependence`, applied to the
lifted pinning and `Q`, gives `g`, `t` and an isomorphism `e` of root data
that matches the star actions. Take `E := e ∘ sepDatum φ P`. Compatibility of
the Galois action on characters reduces to the star action of the lifted
pinning, through `sepDatum_comp_galoisAction` and `sepDatum_comp_starAction`,
the rational chamber hypothesis, and the identity of star and Galois actions
for the Galois-stable pinning `Q` (`starAction_eq_galoisAction`).
