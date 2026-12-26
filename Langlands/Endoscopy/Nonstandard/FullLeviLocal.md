# The local Levi datum of the full Levi subset in characteristic zero

The module `Langlands.Endoscopy.Nonstandard.FullLeviLocal` (namespace
`Langlands.Endoscopy.Weighted.FullLevi`) builds, for a quasi-split pinned group
`A` over a nonarchimedean local field `F` of characteristic zero with a
reductive integral model, a `LocalLevi` datum
(`Langlands.Endoscopy.Weighted.LocalLieFamily`) at the full Levi subset
`Set.univ`, and shows that it is integral. Write `Ω` for the separable closure
of `F`.

## The datum

- `isUnit_weyl`: in characteristic zero the order of the Weyl group of a
  split pinning over `Ω` is invertible in `Ω`.
- `localLevi A hG B hB charts Q E hQ` is the local Levi datum in which the
  ambient group and the Levi are both `A.group`, joined by the identity; the
  integral model is `B`, with parabolic charts `charts` for the identity
  embedding; both pinnings are the pinning `Q` of `A.group` over `Ω`, with
  Levi coordinates `leviCoordinates Q E`
  (`Langlands.Endoscopy.Nonstandard.FullLeviPinning`) for an isomorphism `E` of
  the root datum of `A` with that of `Q`; the torus identification is the
  identity, and `hQ` is the compatibility of these coordinates with `π` and
  `σ`. The remaining fields hold by the identity embedding, maximality of the
  torus of `Q` and `isUnit_weyl`.

## Existence and integrality

`exists_localLevi` assumes that `A.group` is quasi-split, its chamber
rational (`DiagramPinned.RationalChamber`), its Galois action realized by
`π`, `σ` and `φ : Ω ≃ₐ[F] K`
(`PrescribedDiagrams.Realization.GaloisRealizes`), and that `B` is a reductive
integral model. It gives charts, a pinning `Q` over `Ω` with affine torus,
coordinates `E` and compatibility `hQ` such that `localLevi A … charts Q E hQ`
is integral (`LocalLevi.Integral`), together with a point `g` of `A.group`
over `Ω` and an isomorphism `t` of tori such that conjugation by `g` carries
the torus inclusion of the lifted pinning `sepPin φ A.pin` to that of `Q`
composed with `t`, and `E` matches the characters of `sepDatum φ A.pin` through
`t`.

Proof:

1. `exists_integralTorus` (`Langlands.Endoscopy.Nonstandard.FullLeviTorus`)
   gives a closed relative torus of `B` with maximal special and generic
   fibres and a regular cocharacter `ν` over `F` of its generic fibre `T₀`.
2. `LocalParabolics.nonempty_of_integralTorus` gives parabolic charts for the
   identity embedding from this torus.
3. Over `Ω` the generic torus is split and maximal, so it has a root datum
   (`rootDatumExistence`), and `LocalModel.regularPinning` with `ν` gives a
   pinning `Q₀` of `A.group` over `Ω` with torus `T₀` that every Galois
   automorphism preserves (`LocalModel.preserves_regularPinning`).
4. `exists_compatibleCoordinates` compares `Q₀` with the lifted pinning of
   `A` and gives `g`, `t`, `E` and the compatibility of the coordinates.
5. `LocalModel.primitivePinning` rescales the root vectors of `Q₀` to be
   primitive in the model lattice without changing the torus or the Galois
   stability; the resulting pinning `Q` satisfies both primitivity conditions
   of `LocalLevi.Integral`, and its torus condition is the integral torus of
   step 1 with the identity identification.
