# Potential semiabelian reduction of Jacobians

Module `Langlands.AbelianScheme.JacobianPotentialSemiabelianProof`. The
theorem `Langlands.AbelianScheme.jacobianPotentialSemiabelian` proves
`Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement` in every
universe `u`: let `W` be a discrete valuation ring with fraction field `L`,
`c : C ⟶ Spec L` a smooth proper geometrically connected curve and `(J, F)`
an Albanese pair of `C`. Then there is a finite separable extension `L'` of
`L` such that, over every discrete valuation ring `W'` with fraction field
`L'` and a local homomorphism `W → W'` compatible with `L → L'`, the base
change of `J` to `L'` has a Néron model over `W'` with
`HasGeometricSemiabelianReduction`. The exact quantifiers are those of
`Langlands/AbelianScheme/JacobianPotentialSemiabelianStatement.lean`.

## Implemented proof

The proof is one application of `jacobianPotentialSemiabelianReduction`
(`Langlands/AbelianScheme/JacobianPotentialSemiabelianReduction.lean`), which
proves the implication

```text
CurveSemistableReductionStatement.{u} →
  CurveAlbaneseBaseChangeStatement.{u} →
    SemistableJacobianNeronStatement.{u} →
      JacobianPotentialSemiabelianStatement.{u}
```

to three theorems, in this order:

- `curveSemistableReduction`
  (`Langlands/AbelianScheme/CurveSemistableReductionProof.lean`): the
  semistable reduction theorem for curves, localized at the discrete
  valuation rings `W'` of the extension;
- `curveAlbaneseBaseChange`
  (`Langlands/AbelianScheme/CurveAlbaneseBaseChangeProof.lean`): the base
  change of an Albanese pair of `C` along a finite separable field extension
  `L → L'` is an Albanese pair of `C ×_L L'`;
- `semistableJacobianNeron`
  (`Langlands/AbelianScheme/SemistableJacobianNeronProof.lean`): if `C` is
  the generic fibre of a normal semistable curve over a discrete valuation
  ring and `(J, F)` is an Albanese pair of `C`, then `J` has a Néron model
  with `HasGeometricSemiabelianReduction`.

The reduction takes the extension `L'` given by the first theorem. Over each
admissible `W'` the first theorem gives a normal semistable model of
`C ×_L L'`, the second makes the base change of `(J, F)` an Albanese pair of
`C ×_L L'`, and the third gives the Néron model over `W'` with semiabelian
reduction.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`): §7.4, discussion after Theorem 1 (printed pp. 181–182) derives the
semiabelian reduction of a Jacobian after a finite separable extension from
the semistable reduction theorem of curves (§9.2, Theorem 7, printed p. 246)
and from the identification of the identity component of the Néron model of
the Jacobian with `Pic⁰` of a semistable model (§9.7, Corollary 2, printed
p. 287, with §9.2, Example 8, printed p. 246). The three theorems applied
here are these three steps.
