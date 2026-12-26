# Frobenius-form actions from a compatible action over the residue field

This module proves the last step of the descent of the cyclic grading to a
Frobenius form (Waldspurger, *Endoscopie et changement de caractéristique*,
§2.6). Over the algebraic closure the grading is the action of `μ_m` through
`θ`. Suppose an action `a` of `μ_m` on the form over the finite field `k` acts
through `θ` after base change. Then `a` provides all the data of
`GeometricGrading.Form.Action` (`FacetFrobeniusDescent.lean`): a smooth closed
fixed group over `k` that `E.ψ` identifies with the fixed group `Γ.C`, and
grades that match the grades of `Γ.action` under `formLie E.ψ`.

Throughout, `Γ : GeometricGrading t v w`, `E : Γ.Form`,
`kbar = AlgebraicClosure k`, `G_kbar` is the base change of a group scheme `G`
over `k` along `algebraBaseMap k kbar`, and
`a : AutomorphicAction (FiniteOrderAction.rootsGroup k Γ.m) E.G` is an action of
`μ_m` on `E.G` over `k`.

## Main result

`GeometricGrading.Form.nonempty_action_of_rootTwist E a ha : Nonempty E.Action`,
where

```
ha : (GradedNilpotent.rootTwist a Γ.ζ Γ.primitive.pow_eq_one).hom =
  E.ψ.hom ≫ Γ.θ.asIso.hom ≫ E.ψ.inv
```

Here `rootTwist a ζ _` (`RootsOfUnityTwist.lean`) is the automorphism `θ_ζ` of
`(E.G)_kbar` by which the root of unity `ζ ∈ kbar` acts through the base change
of `a`. So `ha` says that the primitive root `Γ.ζ` acts, through `a`, as `θ`
carried across `E.ψ`. The theorem reduces `FrobeniusActionStatement` for `E` to
constructing such a pair `(a, ha)`. The proof has three steps: compatibility
of points (`ActionCompatible.of_rootTwist`), fixed groups
(`ActionCompatible.isRepresentedBy`) and grades (`ActionCompatible.mem_grade_iff`).
`ActionCompatible.nonempty_action` combines them.

## Base change of `μ_m`

- `GeometricGrading.rootsIso Γ` is `Diagonalizable.baseChangeIso`, the
  identification of `(μ_m)_kbar` with `μ_m` over `kbar`.
- `pointUnit_comp_rootsIso_hom`: the identification preserves the value of
  the generating character at a point (`FiniteOrderAction.pointUnit` versus
  `baseChangeRootUnit`). It follows from
  `Diagonalizable.characterPointsEquiv_baseChangeIso_hom`.
- `rootLabel_eq_of_pointLabel`: a point of `(μ_m)_kbar` and its image in `μ_m`
  over `kbar` have the same label relative to `ζ` at every point of the test
  scheme.
- `characterValue_rootsIso`: the character of label `n` of `μ_m` over `kbar`
  takes, at an affine point `s` over a `kbar`-algebra `B`, the same value as
  the character of label `n` over `k` at the point
  `Lie.affineBaseChangeEquiv k kbar _ B (s ≫ rootsIso.inv)`. The proof rewrites
  both values through `Diagonalizable.characterPointsEquiv` and uses its
  naturality.
- `baseChangeRootUnit_one`, `baseChangeRootUnit_mul`: the generator value of
  points of `(μ_m)_kbar` is a monoid map.

## Compatibility of points

`GeometricGrading.Form.ActionCompatible E a` says, for every test scheme `T`
over `kbar`, every point `h` of `(μ_m)_kbar` and every point `g` of `(E.G)_kbar`,
that

```
(a.baseChange _).act h g ≫ E.ψ = Γ.action.act (h ≫ rootsIso.hom) (g ≫ E.ψ).
```

That is, the base change of `a`, read through `E.ψ` and `rootsIso`, is
`Γ.action`.

- `act_rootPointAt_pow ha n`: the point `i ↦ (ζ ^ n) ^ i` (`rootPointAt` at
  `ζ ^ n`, the point with generator value `ζ ^ n`) acts as
  `E.ψ ≫ θ ^ n ≫ E.ψ⁻¹`. The proof is by induction on `n`. The point of `ζ ^ 0`
  is the unit, and the point of `ζ ^ (n+1)` is the product of the points of
  `ζ ^ n` and `ζ`. Both facts are checked on generator values
  (`baseChangeRoot_ext`). The induction step then uses
  `AutomorphicAction.act_mul_left`, `comp_rootTwist_hom`, `ha` and
  `FiniteOrderAction.powHom_add`.
- `ActionCompatible.of_rootTwist ha`: `ha` implies compatibility. Given `h`,
  the test scheme is split by the label of `h ≫ rootsIso.hom`
  (`ConstantFinite.hom_ext_of_const`). On a piece `U` where the label is
  constantly `i`:
  - by `comp_eq_rootPointAt_of_label` and `rootLabel_eq_of_pointLabel`, `h`
    restricts to the point of `ζ ^ i`, which acts as `θ ^ i` by
    `act_rootPointAt_pow`;
  - by `FiniteOrderAction.comp_actPoints_of_label`, `Γ.action` (which is
    `FiniteOrderAction.rootsAction`) also acts there as `θ ^ i`.

## Fixed groups

- `ActionCompatible.isFixed_iff`: a point `g` of `(E.G)_kbar` is fixed by the
  base change of `a` exactly when `g ≫ E.ψ` is fixed by `Γ.action`.
- `ActionCompatible.fixedSubgroup_comap`: the fixed subgroup of the base
  change of `a`, pulled back along `E.ψ⁻¹`, is `Γ.action.fixedSubgroup`.
- `ActionCompatible.isRepresentedBy`: if `j : C ⟶ E.G` represents
  `a.fixedSubgroup`, then `j_kbar ≫ E.ψ.hom` represents
  `Γ.action.fixedSubgroup`. The proof base changes the representation
  (`IsRepresentedBy.baseChange`), uses that the fixed subgroup commutes with
  base change (`AutomorphicAction.fixedSubgroup_baseChange`), composes with
  `E.ψ` (`IsRepresentedBy.comp_iso`) and applies `fixedSubgroup_comap`.

## Grades

The grade of label `n` of an action is its Lie weight space for the character
of label `n` of `μ_m` (`GradedNilpotent.grade`). Membership is tested at every
affine point of `μ_m` over every algebra. The proof does not decompose the Lie
algebra into grades. It compares the two weight conditions over each test
algebra.

- `kernelBaseChange_extend`: extending a Lie vector `X` over `k` first to
  `kbar` and then to a `kbar`-algebra `B` agrees, through
  `Lie.kernelBaseChangeLinearEquiv`, with its extension to `B`.
- `ActionCompatible.targetMapLinear_differential`: the Lie map of `E.ψ`
  intertwines the differential of the base change of `a` at
  `s ≫ rootsIso.inv` with the differential of `Γ.action` at `s`. The
  differentials are actions on dual-number points, and the equality is
  compatibility applied to them.
- `ActionCompatible.differential_formLie_iff`: over a `kbar`-algebra `B` and
  an affine point `s` of `μ_m` over `kbar`, the weight equation for
  `formLie E.ψ X` at `s` under `Γ.action` is equivalent to the weight equation
  for `X` at the corresponding point over `k` under `a`. The proof uses:
  - `lieKernelTargetLinear_map`, `targetMapLinear_differential` and the
    injectivity of the Lie map of `E.ψ` (`Lie.targetMapLinear_injective`);
  - `AutomorphicAction.differential_baseChange`, which identifies the
    differential of the base change of `a` with that of `a`;
  - `kernelBaseChange_extend` and `characterValue_rootsIso`.
- `ActionCompatible.mem_grade_iff`: `X ∈ grade a n ↔ formLie E.ψ X ∈ grade Γ.action n`.
  - Forward: a `kbar`-algebra `B` is a `k`-algebra through `kbar`, and
    `differential_formLie_iff` applies.
  - Backward: for a `k`-algebra `A`, the map
    `Algebra.TensorProduct.includeRight : A → kbar ⊗[k] A` is injective. By
    `Lie.lieKernelMapLinear_injective_of_injective`, the weight equation over
    `A` follows from the weight equation over `kbar ⊗[k] A`. The latter is
    `differential_formLie_iff` at the image point, using
    `AutomorphicAction.differential_naturality` and
    `CocharacterDatum.characterValue_affineMap`.

## Assembling the action

`ActionCompatible.nonempty_action hc hg` builds `E.Action` from compatibility
`hc` and the grade correspondence `hg`. Since `E.G` is smooth and affine,
`CharacterAction.fixedSubgroup_hasSmoothClosedRepresentative` gives a smooth
group `C` over `k` and a closed immersion `j : C ⟶ E.G` representing
`a.fixedSubgroup`. The isomorphism `ψC : C_kbar ≅ Γ.C` is
`IsRepresentedBy.isoOfIsRepresentedBy`, applied to `isRepresentedBy hc` and
`Γ.fixed`. The field `square` is `isoOfIsRepresentedBy_hom_comp`.
`nonempty_action_of_rootTwist` applies this with `of_rootTwist ha` and
`mem_grade_iff`.

## Auxiliary lemmas

`comp_inv_hom_hom`, `comp_hom_inv_hom` and `inv_hom_comp_hom_hom` cancel an
isomorphism of group schemes with its inverse on points.
`zeta_pow_pow_eq_one` and `natCast_m_ne_zero` record that powers of `ζ` are
`m`-th roots of unity and that `m` is invertible in `kbar`.
