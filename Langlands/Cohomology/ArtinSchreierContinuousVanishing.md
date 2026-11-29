# Vanishing of continuous `𝔽_p`-cohomology by Artin–Schreier descent

`Langlands/Cohomology/ArtinSchreierContinuousVanishing.lean`, namespace
`Langlands.HomogeneousCochain`.

The topological half of the vanishing of the `𝔽_p`-cohomology of the fundamental group of a
connected affine scheme of characteristic `p` in degrees `≥ 2` (Katz 1986, Lemma (1.4.3),
p. 79). The algebra is the cochain-level Artin–Schreier descent `exists_d_eq_of_artinSchreier`
of `Langlands/Cohomology/ArtinSchreierCochainDescent.lean`; this file passes from Mathlib's
`continuousCohomology` to those cochains, by the vanishing criterion
`subsingleton_continuousCohomology_succ` of `Langlands/Cohomology/ContinuousCohomologyFunctions.lean`.

## Declarations

- `isLocallyConstant_of_isRightInvariant`: on a topological group, a cochain
  `(Fin m → π) → M` that is right invariant under an open subgroup `K` is locally constant
  (it is constant on the open neighbourhood `{y | ∀ i, (x i)⁻¹ * y i ∈ K}` of `x`).
- `continuousSMul_zmod_ulift'` (local instance): `ULift.{t} (ZMod p)`, with the discrete
  topology, is a topological `ZMod p`-module, in every universe `t`.
- `subsingleton_continuousCohomology_of_artinSchreier`: let `π : Type v` be a compact, totally
  disconnected topological group with surjections `q i : π →* G i` onto finite groups whose
  kernels are open and such that every open normal subgroup of `π` contains some `ker q i`, and
  let `B i` be commutative rings of characteristic `p` with an action of `G i` satisfying the
  hypotheses of `exists_d_eq_of_artinSchreier` (an element of trace `1`; the solutions of
  `b ^ p = b` lie in `ZMod p`; Artin–Schreier equations become solvable at some deeper level).
  Then for every `n` the continuous cohomology
  `continuousCohomology.{0, v, w} (n + 2) (TopRep.of (ContRepresentation.trivial (ZMod p) π (ULift.{max v w} (ZMod p))))`
  is a subsingleton, for every universe `w` (the case `w = 0` is the coefficient module
  `ULift.{v} (ZMod p)` with Mathlib's third universe parameter `0`).

## Proof

By `subsingleton_continuousCohomology_succ` it suffices to write a continuous invariant cocycle
`F : C(Fin (n + 3) → π, ULift (ZMod p))` as the differential of a continuous invariant cochain.
The coefficients are discrete, so `F` is locally constant; on the compact, totally disconnected
group `π` it is then constant on the cosets of `U^(n+3)` for an open normal subgroup `U`
(`Langlands.ProfiniteCohomology.exists_openNormalSubgroup_fin_of_isLocallyConstant`), and so
right invariant under `ker q i ≤ U`. The `ZMod p`-valued cochain `F' = ULift.down ∘ F` is
then an invariant cocycle (`ULift.down` commutes with the differential, `d_comp`) that is right
invariant under `ker q i`, and `exists_d_eq_of_artinSchreier` gives an invariant
`ZMod p`-valued cochain `E'` with `d E' = F' = ULift.down ∘ F` that is right invariant under
some `ker q j`. Since `ker q j` is open, `E'` is locally constant
(`isLocallyConstant_of_isRightInvariant`), so `ULift.up ∘ E'` is continuous; it is invariant
because the action is trivial, and, as `ULift.up` commutes with the differential, its
differential is `ULift.up ∘ F' = F`.
