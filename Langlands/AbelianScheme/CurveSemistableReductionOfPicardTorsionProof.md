# Semistable reduction of pointed curves with full ℓ-torsion in the Picard group

The module `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionProof`
proves `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionStatement`
as the theorem `curveSemistableReductionOfPicardTorsion`.

The statement: let `R` be a discrete valuation ring with fraction field `K`,
let `c : C ⟶ Spec K` be a smooth proper geometrically connected curve of genus
`g = c.genus`, and let `ℓ` be a prime that is nonzero in the residue field of `R`,
with `768 * g < ℓ`. If `C` has a `K`-rational point and an injective group
homomorphism `(ℤ/ℓℤ)^{2g} → Pic(C)`, then there are a scheme `X`, a morphism
`x : X ⟶ Spec R` and `i : C ⟶ X` such that `x` is a semistable curve, `X` has
normal stalks, and `C` is the generic fibre of `x` via `i` (a pullback square
over `Spec K ⟶ Spec R`).

## Proof

The module `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionReduction`
proves the implication `CurveSemistableReductionOfPicardTorsionReductionStatement`:

```
MinimalRegularModelExistenceStatement.{u} →
  PointedGenusZeroSemistableModelStatement.{u} →
    MinimalRegularModelSemistableOfPicardTorsionStatement.{u} →
      CurveSemistableReductionOfPicardTorsionStatement.{u}
```

as `curveSemistableReductionOfPicardTorsionReduction`. The proof here applies
it to proofs of the three premises in the Library:

1. `minimalRegularModelExistence`
   (`Langlands/AbelianScheme/MinimalRegularModelExistence/Proof.lean`): every
   smooth proper geometrically connected curve over `K` has a minimal regular
   proper model over `R`.
2. `pointedGenusZeroSemistableModel`
   (`Langlands/AbelianScheme/PointedGenusZeroSemistableModelProof.lean`): a
   pointed curve of genus zero is the generic fibre of the projective line over
   `R`, a smooth, hence semistable, curve with normal stalks.
3. `minimalRegularModelSemistableOfPicardTorsion`
   (`Langlands/AbelianScheme/MinimalRegularModelSemistableOfPicardTorsionProof.lean`):
   in positive genus, with a rational point and full `ℓ`-torsion in the Picard
   group for a prime `ℓ > 768 g` nonzero in the residue field, every minimal
   regular model is a semistable curve over `R`.

The reduction splits on `c.genus = 0` or `0 < c.genus`. In genus zero it uses
the second premise. In positive genus it takes a minimal regular model from the
first premise. The third premise makes that model semistable. Regularity gives
normal stalks, and the pullback square is part of the definition of a regular
proper model. The Markdown file of each module above describes its proof.

## Sources

- The Stacks Project, version ed88ff78, chapter *Semistable Reduction*
  (tag 0C2P), registered as `stacks-project-ed88ff78-semistable-reduction`.
  The case distinction follows the proof of Theorem 18.1 (tag 0CDN, p. 58):
  Section 15 (genus zero, tag 0CDK, pp. 54–55), Section 16 (genus one,
  tag 0CEG, pp. 55–57) and Section 17 (genus at least two, tag 0CEI,
  pp. 57–58). The minimal models come from Proposition 8.6 (tag 0C2W, p. 35).
- M. Artin and G. Winters, *Degenerate fibres and stable reduction of curves*,
  Topology 10 (1971), pp. 373–383, the original source of the method.
