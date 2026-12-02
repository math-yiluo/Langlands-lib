# Locally constant crossed homomorphisms and the first cohomology

Module `Langlands.Cohomology.Profinite.CrossedHomomorphisms`, namespace
`Langlands.ProfiniteCohomology`.

`G` is a topological group, `k` a commutative ring in the same universe, and `A` a smooth
representation of `G` over `k` (`[IsSmoothRep A]`). `cohomology A n` is the homology of the
complex `cochains A` of locally constant inhomogeneous cochains. The formulas for its first
two differentials in `Langlands.Cohomology.Profinite.InflationRestriction.DegreeOne`
identify `1`-cocycles with locally constant crossed homomorphisms and coboundaries
with maps `g ↦ g · a - a`.

## Declarations

- In `cohomologyπ_one_eq_zero_iff (z : cocycles A 1)`, the class of `z` vanishes if and only if
  there is `a : A` with `z(g) = g · a - a` for all `g`. Here `z(g)` is written
  `(((cochains A).iCycles 1).hom z).1 (fun _ => g)`.
- `exists_cocycles_one_of_crossedHom (f : G → A) (hf : IsLocallyConstant f) (hmul)` shows that if
  `f (g h) = f g + g · f h` for all `g`, `h`, there is `z : cocycles A 1` with `z(g) = f g`
  for all `g`.
- `exists_eq_sub_of_crossedHom [Subsingleton (cohomology A 1)] (f) (hf) (hmul)` shows that if `H¹(G, A)`
  is zero, every locally constant crossed homomorphism `f` is `g ↦ g · a - a` for some `a : A`.

## Proofs

`cohomologyπ_one_eq_zero_iff` unfolds the vanishing of a class in degree `0 + 1` with
`homologyπ_succ_eq_zero_iff`. The cocycle is the differential of a `0`-cochain `w`. The
differential in degree `0` is given by `cochains_d_zero_apply`, `(d w)(g) = g · w() - w()`,
so `a = w()`. Conversely, the constant `0`-cochain `a` has differential `g ↦ g · a - a`. All
three lemmas are in `Langlands.Cohomology.Profinite.InflationRestriction.DegreeOne`.

`exists_cocycles_one_of_crossedHom` takes the locally constant `1`-cochain `v ↦ f (v 0)`. Its
differential vanishes by `cochains_d_one_eq_zero_iff`, and `exists_iCycles_eq_of_d_eq_zero`
lifts it to a cycle.

`exists_eq_sub_of_crossedHom` applies the first two results to `f`. Its cohomology class is zero
because `cohomology A 1` is a subsingleton.
