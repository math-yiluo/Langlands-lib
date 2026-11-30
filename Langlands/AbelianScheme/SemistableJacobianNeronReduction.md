# Semiabelian Néron reduction of Jacobians from a semiabelian group model

The module `Langlands/AbelianScheme/SemistableJacobianNeronReduction.lean`
derives `Langlands.AbelianScheme.SemistableJacobianNeronStatement` from three
statements of the Library, following Bosch, Lütkebohmert and Raynaud, *Néron
Models* (1990), registered as `bosch-lutkebohmert-raynaud-1990-neron-models`,
§7.4, discussion after Theorem 1 (printed pp. 181–182, PDF pp. 188–189).

## Declarations

- `SemistableJacobianNeronReductionStatement`: the proposition

  `NeronModelExistenceStatement → SemiabelianModelNeronStatement →
   SemistableJacobianSemiabelianModelStatement → SemistableJacobianNeronStatement`

  (all in universe `u`, in the namespace `Langlands.AbelianScheme`), where

  - `NeronModelExistenceStatement`
    (`Langlands/AbelianScheme/NeronModelExistenceStatement.lean`) says that
    every abelian scheme over the fraction field of a discrete valuation
    ring has a Néron model;
  - `SemiabelianModelNeronStatement`
    (`Langlands/AbelianScheme/SemiabelianModelNeronStatement.lean`, BLR
    §7.4, Proposition 3) says that if an abelian variety has a smooth,
    separated, quasi-compact commutative group model `G` with
    `G.HasGeometricSemiabelianReduction`, then every Néron model `N` of it
    has `N.HasGeometricSemiabelianReduction`;
  - `SemistableJacobianSemiabelianModelStatement`
    (`Langlands/AbelianScheme/SemistableJacobianSemiabelianModelStatement.lean`,
    BLR §9.4, Theorem 1, with §9.2, Example 8) says that, under the
    hypotheses of `SemistableJacobianNeronStatement`, the Albanese variety
    `J` of the generic fibre has such a group model `G` (in BLR,
    `Pic⁰_{X/V}`).

- `semistableJacobianNeronReduction`: a proof of
  `SemistableJacobianNeronReductionStatement`.

The module proves the implication only; it does not prove the three
hypotheses.

## Proof

Assume the three statements, and let `V`, `K`, `X`, `x`, `C`, `c`, `i`, `J`
and `F` satisfy the hypotheses of `SemistableJacobianNeronStatement`.

1. `SemistableJacobianSemiabelianModelStatement`, applied to these data,
   gives a commutative group scheme `G` over `Spec V` whose structure
   morphism is smooth, separated and quasi-compact, an isomorphism of `J`
   with the generic fibre of `G`, and `G.HasGeometricSemiabelianReduction`.
2. `NeronModelExistenceStatement`, applied to `V`, `K` and `J`, gives a
   Néron model `N : NeronModel V K J`.
3. `SemiabelianModelNeronStatement`, applied to `N` and `G` with the
   properties of step 1, gives `N.HasGeometricSemiabelianReduction`, so `N`
   is the required Néron model.

## Relation to the sources

BLR §7.4, discussion after Theorem 1: for a proper flat model `C` over a
discrete valuation ring `R` of a smooth proper curve `C_K` whose geometric
fibres have at most ordinary double points, `Pic⁰_{C/R}` is a smooth and
separated `R`-group scheme with semi-abelian reduction (§9.4, Theorem 1) and
an `R`-model of the Jacobian `J_K`; by Proposition 3 of §7.4 it is the
identity component of the Néron model of `J_K`, so `J_K` has semi-abelian
reduction. The three hypotheses of the module are the steps of this
argument: the existence of the Néron model (BLR §1.3, Corollary 2, printed p. 16, PDF p. 23), the
semiabelian group model, and Proposition 3.

BLR §9.7, Corollary 2 (printed p. 287, PDF p. 294) proves the same
conclusion for normal semi-stable curves by identifying `Pic⁰_{X/S}` with
the identity component of the Néron model through §9.7, Theorem 1; the
module follows the shorter route of §7.4, which does not use the normality
of `X`.
