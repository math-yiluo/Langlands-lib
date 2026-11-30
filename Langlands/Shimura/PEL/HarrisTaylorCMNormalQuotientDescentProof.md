# Normal-quotient descent of quasi-projective CM representability

The theorem
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmQuasiProjectiveNormalQuotient`
has type exactly `CMQuasiProjectiveNormalQuotientStatement D C preservation
composition unitCoherence associativity comparison symmetry stability square
universality dualityNaturality polarizationStability compatibility h htor` of
the module `Langlands.Shimura.PEL.HarrisTaylorCMDivisionQuasiProjectiveDecomposition`:
for small levels `U' ≤ U` with `U'` normal in `U`, a
`CMLevelQuasiProjectiveRepresentation` at `U'` (a scheme over `Spec F` with an
immersion into a finite projective space over `F`, representing the normalized
Harris CM class presheaf `(smallLevelClassPresheafTower …).obj U'` on the
admissible tests) gives one at `U`. The theorem takes no hypotheses beyond the
parameters of the statement; no division hypothesis is used.

## The Lean proof

The proof term applies the reduction
`cmQuasiProjectiveNormalQuotientStatement_of_premises` of the module
`Langlands.Shimura.PEL.HarrisTaylorCMNormalQuotientReduction` and supplies its
four premises by their proofs in the Library:

| premise | statement | proof | module |
| --- | --- | --- | --- |
| `hG` | `FiniteFreeQuasiProjectiveQuotientStatement` | `Langlands.AlgebraicGeometry.finiteFreeQuasiProjectiveQuotient` | `Langlands.AlgebraicGeometry.FiniteFreeQuasiProjectiveQuotientProof` |
| `hD` | `CMSmallLevelEtaleSheafStatement` | `cmSmallLevelEtaleSheaf` | `Langlands.Shimura.PEL.HarrisTaylorCMEtaleSheafProof` |
| `hL` | `CMSublevelEtaleLiftStatement` | `cmSublevelEtaleLift` | `Langlands.Shimura.PEL.HarrisTaylorCMSublevelEtaleLiftProof` |
| `hO` | `CMNormalSublevelConnectedFibreStatement` | `cmNormalSublevelConnectedFibre` | `Langlands.Shimura.PEL.HarrisTaylorCMNormalQuotientConnectedFibre` |

The premises say, respectively:

- `hG`: a free action of a finite group on a quasi-projective scheme over a
  field, by automorphisms over the field, has an effective quotient that is
  again quasi-projective over the field;
- `hD`: at every small level the normalized class presheaf satisfies the
  sheaf condition for every family of étale morphisms of admissible tests
  whose images cover the target;
- `hL`: for small levels `U' ≤ U`, every class at level `U` becomes, after
  pullback along some étale surjective morphism of admissible tests, the image
  of a class at level `U'` under the forgetting transition;
- `hO`: for `U'` normal in `U` and a connected admissible test, two classes
  at level `U'` with the same image at level `U` differ by the inverse right
  translation of an element of `U`.

All four are stated with the same parameters as the target, except `hG`, which
has no parameters, so the proof term only passes the parameters through.

## The argument of the reduction

Given a representation `R` at `U'` with scheme `X`, the reduction lets the
finite group `U/U'` act on `X` by translating the level data of the universal
class. Small-level rigidity (`cmSmallLevelRigidity`) makes the action free,
and `hG` gives an effective quotient `X ⟶ Y` with `Y` quasi-projective over
`F`. A point `S ⟶ Y` of an admissible test gives a coarse class by pulling
the quotient map back to the étale surjection over `S`, taking the coarse
class of the fine class of the resulting point of `X`, and descending it with
`hD`; compatibility on overlaps holds because two points of `X` with the same
image in `Y` factor through the relation scheme of the action, on whose
summands the coarse classes agree. Conversely, `hL` lifts a coarse class
étale-locally to a fine class; the composite of its point with `X ⟶ Y` agrees
on the kernel pair of the covering, by `hO` applied on each connected
component, and descends to a point of `Y` because étale surjective morphisms
are effective epimorphisms. The two constructions are inverse and natural in
the test, so `Y` with the immersion supplied by `hG` represents the class
presheaf at `U`. The page of the reduction module describes these steps in
detail and their relation to the normal-level covering assertions of
Harris–Taylor (2001), III.1, and Kottwitz (1992), §6.
