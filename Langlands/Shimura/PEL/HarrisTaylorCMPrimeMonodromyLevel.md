# Trivial prime-adic monodromy and the coefficient congruence levels

The module connects the monodromy of a Harris CM abelian scheme at one prime
with the component at that prime of the finite adelic similitude group, and
then with Harris's coefficient congruence levels.

## Monodromy and local components

`pointsMap_eq_one_of_primeTateMonodromyAt_eq_one` works with a polarized
abelian scheme with action `X` over `S`, a geometric point `s`, the Library's
Harris adelic frames `Frame` of its rational full Tate module, the left action
of `π₁(S, s)` on frames by monodromy and the right action of the finite
adelic similitude group. Let `η` be a frame, `γ ∈ π₁(S, s)` and `u` an
element of the finite adelic points of the unitary similitude group with
`γ • η = η · u`. Let `v` be a finite place of `ℚ` with residue characteristic
`p`. If `γ` acts trivially on the rational `p`-adic Tate module
(`primeTateMonodromyAt … v γ = 1`), then the component of `u` at `v`,
`pointsMap (finiteEvaluation v) u`, is the identity.

The proof evaluates the frame identity at `1`: monodromy of `γ` sends
`η(1)` to `η(u')`, where `u' ∈ 𝔸_f ⊗ A` is the underlying element of `u`. Its
`p`-component is therefore fixed (`rationalFullToPrime_monodromy`), so the
`p`-components of `η(u')` and `η(1)` agree. By `localFrameToPrime_evaluation`
these are the images of the evaluations of `u'` and `1` at `v` under
`localFrameToPrime`, which is injective (`localFrameToPrime_injective` of
`AdelicFramePrimeInjective`). Hence the `v`-component of `u'` is `1`. The
similitude factor `μ` of the `v`-component then satisfies
`1 · 1^* = μ`, by the similitude equation (`mem_similitudes_iff`), so it is
also `1`; the needed injectivity of `ℚ_v → ℚ_v ⊗ A` holds because `A` is a
nonzero `ℚ`-vector space and `ℚ_v` is flat over `ℚ`.

## Coefficient congruence levels

Let `ρ` be an algebraic representation of the unitary similitude group over a
number field and `U` a small CM level.

* `mem_cmHarrisCongruenceKernel_of_pointsMap_eq_one`: an element of `U` whose
  component at `p` is the identity lies in `cmHarrisCongruenceKernel D ρ p U m
  k`, the subgroup acting trivially on the stage `k` reductions of Harris's
  integral coefficient lattices at the places above `p`. The action on
  each lattice uses `ρ.placeAction p`, which applies `ρ` to the local
  component (`ρ.actVia` of `pointsMap`). The passage from the opposite level
  group uses inversion, so an identity component still acts as the identity.
* `mem_cmHarrisCoefficientLevel_of_pointsMap_eq_one`: such an element lies in
  every coefficient congruence level `cmHarrisCoefficientLevel D ρ p U m hm k`,
  which is the preimage of that kernel in `U`
  (`cmHarrisCoefficientLevel_subgroupOf`).

## Origin

This is derived. Frames of the adelic Tate module carry a simply transitive
right action of the finite adelic similitude group and a left action of
`π₁(S, s)` by similitudes, as in Kottwitz, *Points on some Shimura varieties
over finite fields*, J. Amer. Math. Soc. 5 (1992), §5, printed p. 391 (source
`kottwitz-1992-points-shimura-finite-fields`). The deduction that trivial
`p`-adic monodromy forces a trivial `p`-component is the injectivity of the
prime components of a frame.
