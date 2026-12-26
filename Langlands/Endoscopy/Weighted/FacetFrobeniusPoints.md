# Homomorphisms over intermediate fields acting on points

Let `k → L → Ω` be fields, with the scalar towers. Let `G`, `H` be groups over `k`. This module
lets a homomorphism `f : G_L ⟶ H_L` act on the points of `G` with values in `Ω`. It then
records how this action behaves under composition, extension of scalars, Galois conjugation and
inner automorphisms, and when it determines `f`. All declarations are in the namespace
`Langlands.GroupScheme`.

## The action

`levelPoints Ω f : G(Ω) →* H(Ω)` sends `y` to
`affineBaseChangeEquiv (affineBaseChangeEquiv⁻¹ y ≫ f)`, where
`Lie.affineBaseChangeEquiv k L G Ω : G_L(Ω) ≃* G(Ω)` identifies points of the base change with
points over `k`. For `L = Ω` and an automorphism `α`, this is `SplitChart.autPoints α`.

- `levelPoints_comp` and `levelPoints_id`; `levelPointsAut` packages the action of
  automorphisms as a monoid homomorphism `Aut G_L →* MulAut G(Ω)`.
- `levelPoints_left`, `levelPoints_left'`: the underlying morphism of `levelPoints Ω f y` is
  `pullback.lift y.left (Spec(L → Ω)) ≫ f.left ≫ pullback.fst`. They follow from
  `Lie.affineBaseChangeEquiv_left` and `affineBaseChangeEquiv_symm_left`.

## Extension of scalars

The following four lemmas are proved by evaluating with `Descent.pullHom_eval` and comparing
with the left formula.

- `levelPoints_pullHom`: pulling `f` back along `Spec Ω → Spec L` does not change its action.
- `levelPoints_pullHom_of_eq`: the same along a tower `L ⊆ L' ⊆ Ω`, for any morphism equal to
  the spectrum of `L → L'`.
- `levelPoints_pullHom_of_comp`: the same for any morphism `q : Spec L' ⟶ Spec L` over
  `Spec k` compatible with the maps from `Spec Ω`, meaning
  `(Spec Ω ⟶ Spec L') ≫ q = (Spec Ω ⟶ Spec L)`.
- `exists_levelPoints_of_le` and `exists_levelPoints_extend`: an isomorphism over an
  intermediate field `E ⊆ K`, or over a field `L` between `k` and `Ω`, extends to `K`, or to
  `Ω`, with the same action on points.

## Finite models

- `levelPoints_eq_of_recovery`: suppose `φ_L` over `L` and `φ` over `Ω` satisfy the recovery
  equation of a finite model. Then they act in the same way on points.
- `FiniteStage.comparison_hom_eq`: the comparison `Descent.FiniteStage.comparison` is the
  inverse of the pullback comparison of the tower. It is checked on the first projection with
  `Descent.FiniteStage.comparison_hom_fst`.
- `levelPoints_isoModel`: a finite model `Descent.FiniteStage.IsoModel` of an isomorphism `e`
  acts on points like `e`.

## Galois conjugation

`levelPoints_descentConjugate`: let `σ ∈ Aut_k(L)` and let `τ ∈ Aut_k(Ω)` extend `σ`. Then
`levelPoints Ω (descentConjugate σ f) y = τ • levelPoints Ω f (τ⁻¹ • y)`, where `•` is the
action of `GaloisPoint.conjugate` on points.

Proof. By `descentConjugate_eq_pullHom` the conjugate is `Descent.pullHom (Spec σ) _ _ f`.
`Descent.pullHom_eval` reduces it to the lift of `y.left` along `Spec(L → Ω) ≫ Spec σ`. That
morphism equals `Spec τ ≫ Spec(L → Ω)`, by `spec_algebraMap_comp_galoisBaseMap`. This gives the
lift `lift_galoisConjugate` of the conjugated point.

## Injectivity and inner automorphisms

- `levelPoints_injective`: for `Ω` algebraically closed, `G_L` reduced and locally of finite
  type, and `H_L` separated, a homomorphism `G_L ⟶ H_L` is determined by its action on
  `Ω`-points. This is `SplitExistence.ext_of_extPoints`.
- `pointValue z` is the `Ω`-point of `G` given by a rational point `z` of `G_Ω`.
  `exists_pointValue_eq` shows that every `Ω`-point arises in this way.
- `levelPoints_innerIso`: `innerIso z` acts on points by conjugation by `pointValue z`
  (`comp_innerIso_hom`).
