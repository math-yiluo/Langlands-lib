# Semiabelian group models of Jacobians from `Pic⁰` of a semistable model

The module
`Langlands/AbelianScheme/SemistableJacobianSemiabelianModelReduction.lean`
derives `Langlands.AbelianScheme.SemistableJacobianSemiabelianModelStatement`
from four statements of the Library, following Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §7.4, discussion after
Theorem 1 (printed p. 181, PDF p. 188): the group model is `Pic⁰_{X/V}`.

## Declarations

- `SemistableJacobianSemiabelianModelReductionStatement`: the proposition

  `SemistablePicardZeroModelStatement → CurvePicardZeroAlbaneseStatement →
   SemistableCurveGeometricFibreStatement →
   SemistablePicardZeroSemiabelianStatement →
   SemistableJacobianSemiabelianModelStatement`

  (all in universe `u`, in the namespace `Langlands.AbelianScheme`), where

  - `SemistablePicardZeroModelStatement`
    (`Langlands/AbelianScheme/SemistablePicardZeroModelStatement.lean`, BLR
    §9.4, Theorem 1) says that a semistable curve `x : X ⟶ Spec V` over a
    discrete valuation ring has a smooth, separated, quasi-compact
    commutative group scheme `G` over `V` whose base change along every
    `t : Spec k ⟶ Spec V`, `k` a field, is the identity component of the
    Picard scheme of the fibre of `x` over `t` (`IsPicardIdentityComponent`,
    `Langlands/AbelianScheme/PicardIdentityComponent.lean`);
  - `CurvePicardZeroAlbaneseStatement`
    (`Langlands/AbelianScheme/CurvePicardZeroAlbaneseStatement.lean`, Milne,
    *Jacobian varieties*, Proposition 6.4 and Remark 6.5) says that for a
    smooth proper curve `c` over a field with `IsAlbanese c J F` and
    `IsPicardIdentityComponent c P`, the group schemes `J` and `P` are
    isomorphic;
  - `SemistableCurveGeometricFibreStatement`
    (`Langlands/AbelianScheme/SemistableCurveGeometricFibreStatement.lean`)
    says that the fibre of a semistable curve over any morphism from the
    spectrum of an algebraically closed field satisfies
    `IsSemistableCurveOverField`;
  - `SemistablePicardZeroSemiabelianStatement`
    (`Langlands/AbelianScheme/SemistablePicardZeroSemiabelianStatement.lean`,
    BLR §9.2, Example 8) says that for a proper semistable curve `p` over an
    algebraically closed field and `IsPicardIdentityComponent p P`, the
    identity component of `P` has a `SplitSemiabelianPresentation`.

- `semistableJacobianSemiabelianModelReduction`: a proof of
  `SemistableJacobianSemiabelianModelReductionStatement`.

The module proves the implication only; it does not prove the four
hypotheses.

## Proof

Assume the four statements, and let `V`, `K`, `X`, `x`, `C`, `c`, `i`, `J`
and `F` satisfy the hypotheses of
`SemistableJacobianSemiabelianModelStatement`. Let `k̄` be
`AlgebraicClosure (IsLocalRing.ResidueField V)` and `t̄` the morphism
`geometricSpecialPoint V : Spec k̄ ⟶ Spec V`.

1. `SemistablePicardZeroModelStatement`, applied to `V` and `x`, gives a
   commutative group scheme `G` over `Spec V` with smooth, separated and
   quasi-compact structure morphism and the fibrewise property. These are
   the witness and its first three properties.
2. Generic fibre. The fibrewise property, applied to the field `K`, the
   morphism `Spec.algebraMap V K` and the given pullback square
   `IsPullback i c x (Spec.algebraMap V K)`, gives
   `IsPicardIdentityComponent c` of the base change of `G` along
   `Spec.algebraMap V K`, which is by definition
   `NeronModelInfra.specGenericFibreInclusion V K`.
   `CurvePicardZeroAlbaneseStatement`, applied to `c` with
   `IsSmoothProperCurve c` and `IsAlbanese c J F`, gives an isomorphism of
   `J.toCommGroupScheme` with this base change.
3. Geometric special fibre. Let `p` be the second projection
   `pullback.snd x t̄ : X ×_V Spec k̄ ⟶ Spec k̄`. It is proper, as a base
   change of the proper morphism `x` (`IsSemistableCurve x` contains
   `IsProper x`). `SemistableCurveGeometricFibreStatement`, applied to `x`,
   `k̄` and `t̄`, gives `IsSemistableCurveOverField p`. The fibrewise
   property, applied to `k̄`, `t̄` and the pullback square of
   `IsPullback.of_hasPullback x t̄`, gives `IsPicardIdentityComponent p` of
   the base change of `G` along `t̄`. `SemistablePicardZeroSemiabelianStatement`
   then gives `H` and the inclusion of the identity component `H ⟶` (base
   change of `G` along `t̄`) with a `SplitSemiabelianPresentation` of `H`,
   which is `G.HasGeometricSemiabelianReduction` by definition.

The normality hypothesis `HasNormalStalks X` of the target statement is not
used.

## Relation to the sources

BLR §7.4, discussion after Theorem 1: for a semi-stable model `C` over a
discrete valuation ring `R` of a smooth proper curve `C_K`, `Pic⁰_{C/R}` is a
smooth and separated `R`-group scheme with semi-abelian reduction (§9.4,
Theorem 1, Deligne; printed p. 259, PDF p. 266) and an `R`-model of the
Jacobian `J_K`. The four hypotheses of the module split this into the
construction of `Pic⁰_{X/V}` with its fibres, the identification of its
generic fibre with the Albanese variety (Milne, *Jacobian varieties*,
registered as `milne-jacobian-varieties-1986-author-2021`, Proposition 6.4
and Remark 6.5, PDF pp. 20–21), the semistability of the geometric special
fibre for the chosen algebraic closure of the residue field, and the
structure of `Pic⁰` of a semistable curve over an algebraically closed field
(§9.2, Example 8, printed p. 246, PDF p. 253).
