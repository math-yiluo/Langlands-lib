# Nearby cycles on charts over the end trait commute with twisting by a base complex: proof

Module `Langlands.Correspondence.Laumon.NearbyBaseLineTensorProof`. The theorem
`Langlands.Henniart.Laumon.nearbyBaseLineTensor` proves
`Langlands.Henniart.Laumon.NearbyBaseLineTensorStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`) at its universe parameter `u`.

SGA 7 XIII (1.4.2.2) and (2.1.1)–(2.1.2) (Deligne, *Le formalisme des cycles évanescents*)
supply the conventions for nearby cycles and for the specialization map that the trait model
follows. The statement's docstring also cites Laumon, *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil* (2.5.2), whose subject is the commutation of
the local Fourier transforms with extension of the constant field. The isomorphism itself is
not constructed here: the twist `nearbyBaseLineTwist` is defined from the dualizable projection
formula for nearby cycles,
`NearbyCyclesModel.nearbyCyclesTwistIso` (module
`WeilConjectures.TraceFormula.Specialization.NearbyCyclesTateTwist`). The proof shows the
dualizability of the base complexes and the three compatibilities (specialization, arithmetic
action, change of coefficients) in the condensed pro-étale model.

## The statement

Let `k` be a field, `f : X ⟶ Spec (endRing k)` a chart over the end trait, `Λ` a commutative
condensed ring and `W₀` a complex on `Spec k`. Write `p : X^nr ⟶ X` for the projection
`strictChartProjection (endStrictRingHom k) f` of the strict chart, `M` for the nearby-cycles
model `traitNearbyModel (endStrictRingHom k) f` (total space `X^nr`, special fibre `i`),
`Ψ = M.nearbyCycles Λ`, `B^nr = strictChartPullback Λ _ f B = Lp^* B`, and
`W = strictBaseLine f Λ W₀`, the pullback of `W₀` to `X` (`chartBaseLine f Λ W₀`, written
`W₀|_X`) and then to `X^nr`. The statement says, for every finite field `k` and every chart `f`:

1. for every `Λ` and every dualizable `W₀` there is a proof `hW` that `W` is dualizable such
   that `IsNearbyBaseLineTwist f Λ W₀ hW B` holds for every complex `B` on `X`: the twist
   `nearbyBaseLineTwist f Λ W₀ hW B : Ψ((B ⊗ W₀|_X)^nr) ≅ Ψ(B^nr) ⊗ Li^* W` takes
   specialization of `B ⊗ W₀|_X` to specialization of `B` tensored with `Li^* W`, and the
   arithmetic action of every `σ` to the tensor product of the actions on `Ψ(B^nr)` and on
   `Li^* W`;
2. for every morphism `a : Λ ⟶ Λ'` of commutative condensed rings and every dualizable `W₀`
   there are proofs `hW`, `hW'` that the pullbacks of `W₀` and of its extension of scalars
   `T_a W₀ = baseLineCoefficientChange a W₀` are dualizable such that
   `IsNearbyBaseLineTwistCoefficient f a W₀ hW hW' B` holds for every `B`: the twists for
   `(B, W₀)` and for `(T_a B, T_a W₀)` correspond under the coefficient comparisons of nearby
   cycles.

The hypothesis that `k` is finite is not used.

## The proof

`nearbyBaseLineTensor` introduces `k`, `X` and `f` and assembles four theorems:

- `isDualizable_strictBaseLine` (module `NearbyBaseLineTwistLemmas`): `W` is dualizable when
  `W₀` is, as the image of `W₀` under the monoidal functors `L(f ≫ endTraitBase k)^*` and `Lp^*`.
- `isDualizable_baseLineCoefficientChange` (same module): `T_a W₀` is dualizable when `W₀` is,
  since `T_a` is the left derived functor of the monoidal left adjoint `Mod.extendScalars`, which
  preserves flat objects, hence monoidal. With the previous item, the pullback of `T_a W₀` is
  dualizable.
- `isNearbyBaseLineTwist` (module `NearbyBaseLineTwistSquares`) for part 1.
- `isNearbyBaseLineTwistCoefficient` (module `NearbyBaseLineTwistCoefficient`) for part 2.

The pages of these modules describe the proofs. In outline: each of the three squares
(specialization, arithmetic action, coefficient change) is first proved in arbitrary categories
with all functors, objects and morphisms as variables (the `_core` theorems of
`NearbyBaseLineTwistLemmas`). The concrete square is then obtained by stating the needed
identities as hypotheses — the definitions of the twist and of the comparison maps, and lemmas
of weil-conjectures and of the Library about specialization, the lax tensor maps of nearby
cycles, pullback exchange and extension of scalars — replacing the large terms by variables,
and applying the core theorem.

## Axioms

`#print axioms Langlands.Henniart.Laumon.nearbyBaseLineTensor` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.Correspondence.Laumon.NearbyBaseLineTwistSquares` and
`Langlands.Correspondence.Laumon.NearbyBaseLineTwistCoefficient`; both import
`Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas`, which imports the statement's
module. Like the statement's module, it removes the instances
`CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric` and makes
`HasDerivedCategory.ofIsGrothendieckAbelian` a local instance; it also removes
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`.
