# A degenerate Lie coset lies in a deeper lattice

`degenerateLieCosetInDeeperLattice` proves
`DegenerateLieCosetInDeeperLatticeStatement`. For a periodic and
adjoint-compatible Lie filtration on the supplied building, a degenerate
coset `X + 𝔤_{x,r+}` with finitely generated `𝔤_{x,r+}` lies in a single
lattice `𝔤_{y,s}` at a reduced building point `y` and a real depth `s > r`.
The proof uses the real-depth lattices throughout and applies when the
affine-root set is empty.

## Proof

Degeneracy gives a nilpotent representative `Z` with
`Z - X ∈ 𝔤_{x,r+}`. Periodicity puts `𝔤_{x,r+}` inside `𝔤_{x,r}`, so
`Z` belongs to the starting lattice. The affine-root arrangement gives a
regular point `c` whose facet closure contains `x`. The regularity
condition is vacuous for an empty affine-root set.
`parahoricContractionInApartment` gives `p ∈ P_x` and a cocharacter of the
apartment torus that contracts `Ad(p) Z`.

The inclusion of `P_x` into the compact stabilizer implies that `p` fixes
the image of `x` in the building. By adjoint equivariance, `Ad(p)`
preserves both `𝔤_{x,r}` and `𝔤_{x,r+}`. In particular, `Ad(p) Z`
belongs to `𝔤_{x,r}`. Write `v` for the cocharacter's direction in the reduced
apartment and `t = r + ⌈-r⌉₊` for the shifted depth.
`lieRootSupportOfApartmentCocharacter` bounds the support of
`𝔪^{⌈-r⌉₊} Ad(p) Z` by the affine-root lattices for which
`t ≤ ψ(x)` and `0 < ψ̇(v)`. Each such root satisfies either `t < ψ(x)`
or `t = ψ(x)` and `0 < ψ̇(v)`, giving the inclusion needed by
`lieCosetPromotionOfPositiveRootSupport`. That theorem uses finite
generation of `𝔤_{x,r+}` and gives one depth `s > r` for the entire
translate `Ad(p) Z + 𝔤_{x,r+}` at `x′ = ε v + x` for sufficiently
small positive `ε`.

For any `Y` in the original coset, `Y - Z` lies in `𝔤_{x,r+}` by
subtracting `Z - X` from `Y - X`. The stability of that submodule gives
`Ad(p) Y - Ad(p) Z ∈ 𝔤_{x,r+}`, so the promoted lattice at `x′`
contains `Ad(p) Y`. The lattice at `y = p⁻¹ · apartmentMap(x′)` is the
image of the apartment lattice under `Ad(p⁻¹)`, which sends
`Ad(p) Y` back to `Y`.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 13.6.7, printed p. 481 (PDF p. 512), uses the contraction
from Proposition 13.6.4 and translates the apartment point along the
cocharacter before applying the inverse parahoric element. The stated
conclusion is the containment at that resulting building point.
Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
