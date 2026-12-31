# Place measures for the same-Levi integral of even special orthogonal groups

`Langlands.Global.EvenOrthogonalPlaceIntertwining` defines the measures and
their compatibility conditions in `Langlands.Global.EvenOrthogonalGroupScheme`.
The construction follows Arthur, *The endoscopic classification of
representations*, §2.3, pp. 82 and 85, especially (2.3.7) and the discussion
of the product of measures following (2.3.14).

## Coordinates at a finite place

Let `K` be a number field, `d ∈ Kˣ` and `G = evenSO K m d`. An element
`D : FinitePlaceData d v` specifies a prime, a p-adic field `F`, a
bicontinuous isomorphism `eF` from `F` to `K_v`, units `dv` and `a` of
`F` with `eF(dv a²) = d`, a unitary additive character of `F` and a
self-dual Haar measure for it. `D.IsComponent b` says that the character
is obtained by evaluating `CuspidalWhittaker.localCharacter K v` at
`b eF(x)`, where `b ∈ Kˣ`. This permits the same rational rescaling of
the standard character at all places.

`finitePlaceEmbedding (m := m) D` first conjugates by the diagonal matrix
with entry `a⁻¹` at the second coordinate of the binary plane and `1`
elsewhere, then applies `eF` and includes the result at `v`. The transport
results of `EvenOrthogonalChamberLocalization` identify the source and
target radicals for weights `e,e'` of the same cuts with the radicals of
the matrix parabolics `Q,Q'` of labels `-e,-e'`.

`LocalQuotient D he he'` is the left quotient `(N_Q ∩ N_Q') \ N_Q'`.
`localChamberMeasure` uses `evenOrthogonalArthurMeasure` with the local
data above. `localIntegralVolume` is the mass of the image of elements
of `N_Q'` whose transported matrix stabilizes the standard lattice at
`v`. This lattice condition makes sense even at bad primes. It does not
require its stabilizer to be a special maximal compact.

## Separating the places

`chamberUnipotentAdelicPoints` realizes `N_P(𝔸_K)` in `G(𝔸_K)`.
`AwayQuotient` intersects the two adelic radicals with a subgroup `H`
before forming the analogous left quotient. The two choices of `H` are
`archimedeanSubgroup` and `finiteAwaySubgroup` at a distinguished finite
place `u`. They consist of the points supported at infinity and those
supported at the finite places other than `u`, respectively.

`IsPinnedAwayMeasure` requires right invariance and finiteness on compact
sets for the Borel measure on the latter quotient. The image of the
points integral everywhere away from `u` has mass
`∏ᶠ v ≠ u, localIntegralVolume (A v) he he'`. The condition includes
that the local masses are one at all but finitely many places. This
makes the finite product convention unambiguous.

`IsFubiniCompatible` requires right invariance and finiteness on compact
sets at infinity. For every measurable nonnegative `f` on `G(𝔸_K)`
invariant on the left by `N_P(𝔸_K)`, it equates the integral for
`intertwiningMeasure` with

```
∫_{n_u} ∫_{n_∞} ∫_{n_f} f(ι_u(n_u) n_∞ n_f).
```

Here `n_f` ranges over the quotient at the finite places away from
`u`. The local measure at `u` is `localChamberMeasure`. The global
integral uses the quotient by `N_P(𝔸_K) ∩ N_P'(K)` in `N_P'(𝔸_K)`,
with `N_P'(K) \ N_P'(𝔸_K)` of volume one. Left invariance removes the
dependence on the representatives chosen in each integral.

Both conditions are definitions. The construction uses the no-wing
chambers of the connected group. It allows empty cuts, the split binary
plane, ramified discriminants and dyadic places.
