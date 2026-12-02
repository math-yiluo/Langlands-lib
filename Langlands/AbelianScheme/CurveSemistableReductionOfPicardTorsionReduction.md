# Semistable reduction of pointed curves with full ℓ-torsion from minimal models

The module `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionReduction`
reduces `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionStatement`
to three propositions: the existence of minimal regular models, semistable
reduction in genus zero, and the semistability of minimal regular models in
positive genus. It defines the implication and proves it. It does not prove
the three propositions.

## Contents

- `IsRegularProperModel.hasNormalStalks`: if `IsRegularProperModel c x i`
  (from `Langlands/AbelianScheme/MinimalRegularModel.lean`), then
  `Langlands.AlgebraicGeometry.HasNormalStalks X`: every stalk of `X` is an
  integrally closed domain.
- `CurveSemistableReductionOfPicardTorsionReductionStatement`, the
  proposition

  ```
  MinimalRegularModelExistenceStatement.{u} →
    PointedGenusZeroSemistableModelStatement.{u} →
      MinimalRegularModelSemistableOfPicardTorsionStatement.{u} →
        CurveSemistableReductionOfPicardTorsionStatement.{u}
  ```

  whose premises are the statements of
  `Langlands/AbelianScheme/MinimalRegularModelExistenceStatement.lean`,
  `Langlands/AbelianScheme/PointedGenusZeroSemistableModelStatement.lean` and
  `Langlands/AbelianScheme/MinimalRegularModelSemistableOfPicardTorsionStatement.lean`:
  1. every smooth proper geometrically connected curve over the fraction
     field of a discrete valuation ring `R` has a minimal regular model over
     `R` (Stacks Project, *Semistable Reduction*, Proposition 8.6);
  2. such a curve of genus zero with a rational point is the generic fibre
     of a normal semistable curve over `R` (*Semistable Reduction*,
     Section 15);
  3. if such a curve has positive genus `g`, a rational point and an
     injective homomorphism `(ℤ/ℓℤ)^{2g} → Pic(C)` for a prime `ℓ > 768 g`
     invertible in the residue field of `R`, then every minimal regular model
     of it is a semistable curve over `R` (*Semistable Reduction*,
     Sections 16 and 17).
- `curveSemistableReductionOfPicardTorsionReduction`, a proof of
  `CurveSemistableReductionOfPicardTorsionReductionStatement`.

## Proof

*`IsRegularProperModel.hasNormalStalks`.* The first component of
`IsRegularProperModel c x i` is `AlgebraicGeometry.IsRegular X`: every stalk
of `X` is a regular local ring. A regular local ring is a domain (the
instance `IsRegularLocalRing.isDomain` of the weil-conjectures package), and
the stalks of a regular scheme are integrally closed
(`AlgebraicGeometry.IsRegular.isIntegrallyClosed_stalk`, also from the
weil-conjectures package).

*`curveSemistableReductionOfPicardTorsionReduction`.* Assume the three
premises and take the data and hypotheses of
`CurveSemistableReductionOfPicardTorsionStatement`: a discrete valuation
ring `R` with fraction field `K`, a curve `c : C ⟶ Spec K` with
`IsSmoothProperCurve c`, a prime `ℓ` nonzero in the residue field with
`768 * c.genus < ℓ`, a rational point and an injective homomorphism
`φ : Multiplicative (Fin (2 * c.genus) → ZMod ℓ) →* C.Pic`. The proof
distinguishes `c.genus = 0` and `0 < c.genus` (`Nat.eq_zero_or_pos`).

- If `c.genus = 0`, the genus zero premise, applied to `c`, the genus
  hypothesis and the rational point, gives the required `X`, `x` and `i`
  directly.
- If `0 < c.genus`, the existence premise gives `X`, `x : X ⟶ Spec R` and
  `i : C ⟶ X` with `IsMinimalRegularModel c x i`. The third premise, applied
  to all hypotheses, gives `IsSemistableCurve x`.
  `IsRegularProperModel.hasNormalStalks`, applied to the first component of
  `IsMinimalRegularModel`, gives `HasNormalStalks X`. The pullback square is
  the last component of `IsRegularProperModel`.

The hypotheses on `ℓ` and `φ` are used only in positive genus.

## Relation to the sources

Source: the Stacks Project, version ed88ff78, chapter *Semistable Reduction*
(tag 0C2P), registered as `stacks-project-ed88ff78-semistable-reduction`
(printed page numbers equal PDF page numbers). The case distinction follows
the proof of Theorem 18.1 (tag 0CDN, printed p. 58), which refers to
Section 15 (genus zero, tag 0CDK, printed pp. 54–55), Section 16 (genus one,
tag 0CEG, printed pp. 55–57) and Section 17 (genus at least two, tag 0CEI,
printed pp. 57–58). In the situation after the reduction step of each
section (a rational point and, in positive genus, full `ℓ`-torsion), genus
zero is handled by the explicit model `P¹_R`. In positive genus,
Sections 16 and 17 take a minimal model (Definition 8.4, tag 0C2V, printed
p. 34), which exists by Proposition 8.6 (tag 0C2W, printed p. 35), and show
that it is at-worst-nodal of relative dimension one. A minimal model is
regular, so its local rings are regular, hence integrally closed domains.
The Markdown files of the three premises explain how each matches its
source; the original source of the method is M. Artin and G. Winters,
*Degenerate fibres and stable reduction of curves*, Topology 10 (1971).
