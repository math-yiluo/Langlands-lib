# Inertia acts trivially on a pinned group with a reductive integral model

This module proves that the inertia group acts trivially on the root datum
of a pinned group over a nonarchimedean local field of characteristic zero,
once the group has a reductive integral model and its chosen chamber is
rational. It is the geometric input of `UnramifiedActionStatement` in
[UnitRealizationSteps](UnitRealizationSteps.md), whose proof is in
[UnramifiedActionProof](UnramifiedActionProof.md).

## Two facts on automorphisms of root pairings

- `rootPairingAut_eq_one_of_weightMap`: an automorphism of a root pairing
  that fixes every weight is the identity. This holds because an
  automorphism is determined by its action on weights
  (`RootPairing.Equiv.weightHom_injective`).
- `rootPairingAut_eq_one_of_comp_eq_self`: if `e` is an equivalence of root
  pairings and `g` an automorphism with `e ∘ g = e`, then `g` is the
  identity. The weight map of `e` is bijective, so `g` fixes every weight.

## The theorem `modelInertia`

Let `A : DiagramPinned F K` with `A.RationalChamber`, let `M` be an integral
model of `A.group` over the integers of `F` with `IsReductive M.group`, let
`φ : SeparableClosure F ≃ₐ[F] K`, and let `τ` be in the inertia group
`separableInertia F`. Then
`A.pin.galoisAction ((φ.symm.trans τ).trans φ) = 1`.

This is the familiar fact that a reductive group over the integers of a
local field splits over the maximal unramified extension. The Lean proof
goes as follows.

1. The generic fibre `A.group` and the special fibre of `M.group` are
   connected reductive (`IsReductive.isConnectedReductive_algebraMap`, with
   the generic identification `M.genericIso`).
2. `IntegralModel.exists_isMaximalSplitTorus_baseChangeUnramified` gives a
   split torus `T` over the integers of the inertia fixed field
   `E = inertiaFixedField F` whose generic fibre is a maximal torus of the
   base change of `A.group`.
3. Make `K` an `E`-algebra through `φ`. Since `τ` fixes `E`
   (`mem_inertiaFixedField_iff`), the automorphism
   `σ₀ = (φ.symm.trans τ).trans φ` of `K` is `E`-linear. Call it `σ`.
4. The base change of `T` to `E` is a split torus. From it,
   `GaloisPinningData.ofSplittingField` builds Galois pinning data `d'` over
   `E` for the base change of `A.group` to `E`. The Galois action of `σ` on
   `d'` is computed on the characters of a split torus, so it is trivial
   (`StarActionIndependence.galoisAction_weightMap_apply` and
   `TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus`). Hence the
   star action of `σ` on `d'` is trivial.
5. `StarActionIndependence.starActionIndependence` compares the star actions
   of `d'` and of the base change `A.pin.baseChange E` through an
   equivalence of root data. So the star action of `σ` on
   `A.pin.baseChange E` is trivial.
6. `GaloisPinningData.baseChangeRootDatumEquiv_comp_starAction` moves this
   back to `A.pin`: the star action of `σ₀` on `A.pin` is trivial.
7. Since the chamber is rational, the Galois action of `σ₀` equals its star
   action. So it is trivial.

The proof raises `maxHeartbeats` to `1000000`.
