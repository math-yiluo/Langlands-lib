# Point stalk cohomology along isomorphisms, maps of special fibres and shifts

## Setting

`Λ` is a commutative condensed ring object, `k` a field, and `A` a ring with a
map `ι` to the strict henselization of the end ring of `k`. For a scheme `X`
over `Spec A`, complexes on its strict special fibre `strictChartSpecial ι f`
have point stalk cohomology `pointStalkCohomology Λ f C x n`: the `n`-th
cohomology of the coefficient sections of the derived pullback of `C` to a
point `x : Spec F ⟶ strictChartSpecial ι f` (defined in
`NearbyCycleContinuity`).

## Contents

- `pointStalkCohomologyMapIso`: an isomorphism `C ≅ C'` of complexes on the
  strict special fibre induces an isomorphism of their stalk cohomology at
  every point and in every degree.
- `pointStalkCohomologyPullbackIso`: for a map `m` of strict special fibres
  and points `x`, `y` with `x ≫ m = y`, the stalk cohomology of `Lm^* C` at `x`
  is the stalk cohomology of `C` at `y`. The proof composes the derived
  pullbacks along `x` and `m` (`leftDerivedUpperStarCompOfEq`).
- `pointStalkCohomologyShiftIso`: for integers with `a + n = n'`, the stalk
  cohomology of `D[a]` in degree `n` is the stalk cohomology of `D` in degree
  `n'`. The proof uses `pointStalkShiftIso` from `LocalFourierComparison` and
  the shift isomorphism of the homology functor.

## Source

These are formal properties of derived pullback, pushforward and cohomology.
They are used to read off a degree-one stalk of the local Fourier transform
from a degree `-1` stalk of the global vanishing cycles, as in the proof of
Proposition (2.5.3.1) of Laumon (1987), printed p. 166, which identifies
local vanishing cycles with global ones through Lemme (2.4.2.1), printed
p. 162.
