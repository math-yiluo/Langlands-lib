# Vanishing of `H¹` of very negative powers of an ample line bundle

`AmpleInverseFirstCohomologyVanishingStatement` asserts the following. Let `K` be an
algebraically closed field, `f : X ⟶ Spec K` a morphism that is smooth of relative dimension
`d + 2` and proper, with `X` connected, and let `L` be an ample line bundle on `X`
(`LineBundle.IsAmple`). Then there is `m₀` such that for every `m ≥ m₀` the first cohomology
`relativeCohomology f 1` of the `m`-th tensor power `tensorPow L.inverse.obj m` is zero.
Here `L.inverse` is the Library's chosen tensor inverse of `L` (`LineBundle.inverse`), so the
sheaf is `L⁻ᵐ = L^{⊗ -m}` and the claim reads `H¹(X, L^{⊗ -m}) = 0` for `m ≫ 0`.

## Source

This is a special case of Stacks, Lemma 33.48.2 (Enriques–Severi–Zariski), registered as
`stacks-enriques-severi-zariski-0fvd-2026-11-30`: for a proper scheme `X` over a field, an
ample invertible module `L` and a coherent module `F` with `depth(F_x) ≥ 2` at every closed
point `x`, one has `H¹(X, F ⊗ L^{⊗ m}) = 0` for `m ≪ 0`. The statement here takes
`F = 𝒪_X`. Its hypotheses imply the depth condition: a scheme smooth of relative dimension
`d + 2` over a field has regular local rings, and at a closed point the local ring has
dimension `d + 2 ≥ 2`, so its depth is `d + 2 ≥ 2`.

## Scope

The statement is restricted to algebraically closed fields, to connected `X` and to the
structure sheaf; Stacks proves the vanishing over every field and for every coherent module
satisfying the depth condition. The restriction to dimension at least two is essential: on a
smooth proper curve `H¹(X, L^{⊗ -m})` grows with `m`. This file states the proposition and
does not prove it. Stacks, Lemma 33.48.3 deduces from it that the zero scheme of a regular
section of an ample line bundle is connected.
