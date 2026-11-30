# Potential semiabelian reduction of Jacobians from semistable reduction of curves

The module `Langlands/AbelianScheme/JacobianPotentialSemiabelianReduction.lean`
derives `Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement` from
three statements of the Library, following Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §7.4, discussion after
Theorem 1 (printed pp. 181–182, PDF pp. 188–189).

## Declarations

- `IsSmoothProperCurve.pullback_snd`: if `c : C ⟶ S` satisfies
  `IsSmoothProperCurve c`, then so does `pullback.snd c g` for every
  `g : S' ⟶ S`. Smoothness of relative dimension one, properness and
  geometric connectedness are stable under base change; the proof uses
  Mathlib's base-change instances for `SmoothOfRelativeDimension`,
  `IsProper` and `GeometricallyConnected`.
- `JacobianPotentialSemiabelianReductionStatement`: the proposition

  `CurveSemistableReductionStatement → CurveAlbaneseBaseChangeStatement →
   SemistableJacobianNeronStatement → JacobianPotentialSemiabelianStatement`

  (all in universe `u`), where

  - `Langlands.AbelianScheme.CurveSemistableReductionStatement` is the
    semistable reduction theorem for curves (BLR §9.2, Theorem 7),
    localized at the points over the closed point: for a smooth proper
    geometrically connected curve `C` over `L`, there is a finite separable
    extension `L'` of `L` such that over every `W'` as in the target, the
    base change `C ×_L L'` is the generic fibre of a normal semistable curve
    over `W'`;
  - `Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement` says that the
    base change of an Albanese pair `(J, F)` of `C` along a finite separable
    field extension `L → L'` is an Albanese pair of `C ×_L L'`;
  - `Langlands.AbelianScheme.SemistableJacobianNeronStatement` says that if
    `C` is the generic fibre of a normal semistable curve over a discrete
    valuation ring `V` and `(J, F)` is an Albanese pair of `C`, then `J` has
    a Néron model over `V` with `HasGeometricSemiabelianReduction` (BLR
    §9.7, Corollary 2, with §9.2, Example 8).

- `jacobianPotentialSemiabelianReduction`: a proof of
  `JacobianPotentialSemiabelianReductionStatement`.

The module proves the implication only; it does not prove the three
hypotheses.

## Proof

Let `W`, `L`, `c : C ⟶ Spec L`, `J` and `F` be as in the target, with
`IsSmoothProperCurve c` and `IsAlbanese c J F`.

1. The semistable reduction statement, applied to `W`, `L` and `c`, gives
   a field `L'` with an `L`-algebra structure, finite and separable over
   `L`. This `L'` is the witness of the target.
2. Let `W'` be a discrete valuation ring with the algebra structures and
   instances of the target. The semistable reduction statement, applied to
   `W'`, gives a scheme `X`, a semistable curve `x : X ⟶ Spec W'` with `X`
   normal, and `i : C ×_L L' ⟶ X` making the square with
   `c' = pullback.snd c (Spec.algebraMap L L')`, `x` and
   `Spec.algebraMap W' L'` a pullback.
3. The base change statement, applied to `L → L'`, `c`, `J` and `F`, with
   the finiteness and separability of `L'` over `L` from step 1, gives
   `F'` with `IsAlbanese c' J' F'`, where `J'` is
   `(baseChange (Spec.algebraMap L L')).obj J`; the condition relating
   `F'` to `F` is not needed.
4. `IsSmoothProperCurve c'` holds by `IsSmoothProperCurve.pullback_snd`.
5. The Néron model statement, applied to `V = W'`, `K = L'`, `x`, `c'`,
   `i`, `J'` and `F'`, gives a Néron model
   `N : NeronModel W' L' J'` with `N.HasGeometricSemiabelianReduction`,
   which is the conclusion of the target for `W'`.

## Relation to the sources

BLR §7.4, discussion after Theorem 1: for the Jacobian `J_K` of a smooth
proper curve `C_K`, after a finite separable extension of `K` there is a
proper flat model `C` with at most ordinary double points in its geometric
fibres, `Pic⁰_{C/R}` is the identity component of the Néron model of
`J_K`, and so `J_K` has semi-abelian reduction. The three hypotheses of
the module are the steps of this argument: the semistable model
(Theorem 7 of §9.2), the passage from `J` to the Jacobian of the base
change of `C`, and the Néron model of that Jacobian (§9.7, Corollary 2,
with §9.2, Example 8). The Markdown of each hypothesis gives its sources.
