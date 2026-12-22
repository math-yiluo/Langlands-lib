# Reduction of Kaletha's Lemma 3.4 to Borel–Serre for inner forms

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §3.3, Lemma 3.4 and its
proof, printed p. 574.

This file states the reduction and does not prove it.

## Statement

`Langlands.Endoscopy.Rigid.RigidH1FiniteReductionStatement` is the implication

`LocalDuality.InnerFormH1FiniteStatement → RigidH1FiniteStatement`.

`RigidH1FiniteStatement` (Lemma 3.4, in `Langlands.Endoscopy.Rigid.CohomologyStatement`) asserts
that `H¹(u → W, Z → G)` is finite for a local field `F` of characteristic `0`, any extension
`W` of `Γ` by `u`, an affine group scheme `G` locally of finite type over `F` and a finite
central monomorphism `Z → G`. `InnerFormH1FiniteStatement` (in
`Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement`) asserts that the Galois
cohomology of an inner form of `G`, given by a locally constant `c : Γ → G(K)` with defect in
the image of `Z(K)`, is finite (Borel–Serre; Serre, *Galois Cohomology*, III.4.3, Theorem 4).

## Relation to the source

Kaletha's proof of Lemma 3.4 has two steps:

1. `Hom(u, Z)^Γ` is finite, so the restriction map
   `H¹(u → W, Z → G) → Hom(u, Z)^Γ` has finite target.
2. Each fibre of the restriction map is in bijection with `H¹(Γ, G^{z₀})` for a twist `G^{z₀}`
   of `G` by a rigid cocycle `z₀` in that fibre, which is finite by Borel–Serre.

The second step is where `InnerFormH1FiniteStatement` enters: the twisted Galois action on
`G(K)` defined by `z₀` is `σ ⋆ g = z₀(w) σ(g) z₀(w)⁻¹` for any `w ∈ W` over `σ`, which is of the
form `c(σ) σ(g) c(σ)⁻¹` for a locally constant `c : Γ → G(K)` congruent to `z₀` modulo `Z(K)`.
The first step uses only the structure of `u` and the finiteness of `Z(K)`; it is part of the
proof of the reduction, not a hypothesis.
