# Continuous homomorphisms into `GL_n(ℂ)` with open kernel

The module `Langlands.Stabilization.Elliptic.OpenKernel` proves the standard fact
that a continuous homomorphism from a profinite group such as an absolute Galois
group into `GL_n(ℂ)` is trivial on an open subgroup. The module
`Langlands.Stabilization.Elliptic.GaloisDatum` uses it to show that an endoscopic
datum with a continuous section gives an extension datum, whose outer action is
required to be trivial on an open subgroup of the Galois group.

## Declarations

- `HasSmallOpenSubgroups W` says that every neighbourhood of the identity of the
  topological group `W` contains an open subgroup. Profinite groups have this
  property.
- `complexGL_noSmallSubgroups n` states that `GL_n(ℂ)` has no small subgroups: there
  is a neighbourhood `N` of the identity such that every subgroup contained in `N`
  is trivial.
- `exists_openSubgroup_le_ker hW f hf` states that for `W` with small open subgroups,
  every continuous homomorphism `f : W →* GL_n(ℂ)` has an open subgroup `U ≤ ker f`.
- `galois_hasSmallOpenSubgroups F` states that `Gal(F̄/F)`, with the Krull topology,
  has small open subgroups.

## Proofs

**No small subgroups.** Take `N = {g : ‖g − 1‖ < 1/2}`, using the operator norm on
matrices (`Matrix.Norms.Operator`); it is open since `g ↦ ‖g − 1‖` is continuous on
`GL_n(ℂ)`. For a matrix `Y` with `‖Y‖ < 1/2`, the identity
`(1 + Y)² − 1 = 2Y + Y²` and `‖Y²‖ ≤ ‖Y‖²` give

  `‖(1 + Y)² − 1‖ ≥ 2‖Y‖ − ‖Y‖² ≥ (3/2)‖Y‖`.

If a subgroup `H ⊆ N` contained `g ≠ 1`, every power `g^(2^k)` lies in `H ⊆ N`, so by
induction on `k`, with `Y = g^(2^k) − 1`,

  `‖g^(2^k) − 1‖ ≥ (3/2)^k ‖g − 1‖`.

The right side is unbounded, which contradicts `‖g^(2^k) − 1‖ < 1/2`.

**Open kernel.** The preimage `f⁻¹(N)` is a neighbourhood of `1` by continuity, so it
contains an open subgroup `U`. The image `f(U)` is a subgroup contained in `N`, hence
trivial, that is, `U ≤ ker f`.

**Galois groups.** Mathlib's description of the Krull topology,
`krullTopology_mem_nhds_one_iff`, says that each neighbourhood of `1` contains the
fixing subgroup of some finite intermediate field `E`; that subgroup is open by
`IntermediateField.fixingSubgroup_isOpen`.
