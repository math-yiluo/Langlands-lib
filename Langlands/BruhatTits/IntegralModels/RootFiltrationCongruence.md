# Root-filtration models of roots without higher multiples and their congruence subgroups

Module `Langlands.BruhatTits.IntegralModels.RootFiltrationCongruence`.
All declarations are at an arbitrary universe `u`.

## Setting and provenance

`F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified
extension with integers `𝒪 = fixedFieldIntegers F`, and `C : MaximalUnramified.BuildingData F G`
building data of a group `G` over `K`. For an apartment point `x`, a relative root `a` and a
real `r`, `C.apartment.filtration x a r` is the root-depth subgroup `U_{a,x,r}`.
`RelativeRoot.HasNoHigherRoots C.i a` says that no multiple `n • a` with `n ≥ 2` is a
relative root: `a` is not multipliable (it may be divisible).

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Proposition C.5.1 (printed
pp. 703–704) constructs, for every relative root `a`, a smooth connected model `𝒰_{a,x,r}` of
the root group with `𝒰_{a,x,r}(𝒪) = U_{a,x,r}`. For the valuation normalized by
`ω(K^×) = ℤ` and a nonmultipliable root `a`, it says that the `n`-th congruence group scheme
of `𝒰_{a,x,r}` is `𝒰_{a,x,r+n}`, so that the `n`-th congruence subgroup of `𝒰_{a,x,r}(𝒪)` is
`U_{a,x,r+n}`; this is the input to Proposition 8.5.16. For a multipliable root `a` the
proposition also constructs a smooth
connected model `𝒰_{a,x,r,s}` of the block `U_{a,x,r} U_{2a,x,s}`, and for the normalized
valuation and `s ≤ 2r` its `n`-th congruence group scheme is `𝒰_{a,x,r+n,s+n}`; the source
warns that the formula `(𝒰_{a,x,r})_n = 𝒰_{a,x,r+n}` fails for multipliable `a`. This module
proves the existence of the model and the congruence formula for roots without higher
multiples. The models are the root-field depth models
`rootFieldDepthModelOfOrbit` (module `RootFieldDepthOfOrbit`), used in the same way as in the
proof of KP Lemma C.5.3 in the module `RootDepthKernelNoHigher`.

## Statements

- `IntegralModel.congruenceSubgroupAt_eq_of_integralPoints_eq`: over a local domain where
  smooth model homomorphisms extend (`HasSmoothHomExtension`), two smooth models of the same
  group with the same integral points have the same `k`-th congruence subgroups for every
  `k : ℕ+`.
- `exists_rootModel_congruence_of_rootOrbit`: in the field-level setting of
  `specialFibreKernel_properties_of_rootOrbit` (module `RootDepthKernelNoHigher`: a
  connected reductive group over a field with a surjective Henselian `ℤ`-valuation, a
  maximal split torus inside a closed maximal torus split by a finite Galois extension, an
  apartment class satisfying the compatibility V 6, a root `a` without higher multiples and
  an absolute root `β` whose Galois orbit is the restriction fibre of `a`), for every
  representative `q : U → G` of the root subgroup of `a` with `U` affine, and every real
  `r`, there is a smooth model `M` of `U` with geometrically connected fibres such that
  `q(M(𝒪)) = U_{a,y,r}` and `q(M.congruenceSubgroupAt n) = U_{a,y,r+n}` for all `n : ℕ+`.
- `exists_unramifiedRootModel_congruence_of_noHigherRoots`: the same over
  `𝒪 = fixedFieldIntegers F` for the building data `C`, any apartment point `x`, any
  relative root `a` with `HasNoHigherRoots C.i a`, any representative `q : U → G` of its
  root subgroup with `U` affine, and any real `r`.

## Implemented proof

`congruenceSubgroupAt_eq_of_integralPoints_eq` extends the identity of the generic group to
homomorphisms of models in both directions and applies `Hom.map_mem_congruenceSubgroupAt`
to each.

For `exists_rootModel_congruence_of_rootOrbit`, after substituting the valuation ring and
the torus factorization, the published identity
`filtration_eq_additiveRootFiltration_rootFieldDepthShift` writes every `U_{a,y,t}` as the
additive root-field filtration at depth `t - c`, for the root-field depth shift `c`. The
model is `rootFieldDepthModelOfOrbit` at depth `r - c`; its smoothness, connected fibres
and point image come from `RootFieldDepthOfOrbit`. The model is by definition a
`separableIsoDepthModel`, so `separableIsoDepthModel_congruenceSubgroupAt` (module
`SeparableDepthCongruence`) identifies its `n`-th congruence subgroup with the integral
points of the model at depth `r - c + n = (r + n) - c`, whose image is `U_{a,y,r+n}`.

`exists_unramifiedRootModel_congruence_of_noHigherRoots` constructs the field-level data
exactly as the proof of `unramifiedNoHigherRootDepthKernel`: the torus centralizer of the
maximal split torus (`fieldCentralizerRepresentability`, a torus because `G` is quasi-split
over `K`), its maximality, a finite Galois splitting field (`torusFiniteGaloisSplitting`),
the absolute root datum (`rootDatumExistence`) and the orbit identity
`rootOrbit_eq_restrictionFiber_of_torusCentralizer`; it then applies the field-level
theorem with the valuation `MaximalUnramified.valuation F`.
