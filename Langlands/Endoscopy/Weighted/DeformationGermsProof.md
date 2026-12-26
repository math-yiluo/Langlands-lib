# Ordinary unit germs from the two deformations

The module `Langlands.Endoscopy.Weighted.DeformationGermsProof` proves
`deformationGerms : DeformationGermsStatement.{u,v,t,s,e,m,x,y,z}`, the
statement of [DeformationGerms](DeformationGerms.md). From the families of
twisted unit integrals on the original center and on the centers of the
inducing Levis, it gives the compact values of the deformations, the orbit
charts, `W.Realizes (W.form W.top) shift coordinateRadius` and the expansion
of the top form on the geometric span with constant term the unshifted value.

The proof is one application.

| Step | Theorem | Module |
| --- | --- | --- |
| `UnitSumStatement.{t,m,e,x,y,z}` implies `DeformationGermsStatement` | `deformationGerms_of` | [DeformationGermsReduction](DeformationGermsReduction.md) |
| `OuterFiberStatement` and `AssemblyLimitStatement` imply `UnitSumStatement` | `unitSum_of` | [UnitDeformationReduction](UnitDeformationReduction.md) |
| `OuterFiberStatement` | `outerFiberStatement` | [OuterFiberProof](OuterFiberProof.md) |
| `AssemblyLimitStatement` | `assemblyLimit` | [OrbitAssemblyProof](OrbitAssemblyProof.md) |

`unitSum_of` uses `OuterFiberStatement` in the universes
`{t,m,e,t,v,t,y,t,z}` of `unitTerms`, where the groups live in the universe of
the field. `outerFiberStatement` is universe polymorphic and provides this
instance.

## Outline of the argument

The page [DeformationGermsReduction](DeformationGermsReduction.md) describes
the steps in detail.

1. **Original center.** The family indexed by the original orbit and the terms
   of the diagram lies in the span of `unitTerms`. By `UnitSumStatement` its
   coefficient sum has a compact value at its `limUnder`. Splitting off the
   original orbit, which has coefficient one, shows that this sum is the
   deformation `W.deformation shift γ H`. The hypothesis says that its
   `limUnder` is the unshifted value.
2. **Second center.** On the torus of the `InducedFamily`, with its own
   separating set of characters, `UnitSumStatement` gives the compact value
   of the sum over the interval $L\le R\le H$. The hypothesis says that its
   `limUnder` is the value on the induced generator. The other components of
   the orbit charts are part of the hypothesis.
3. **Unit germs.** `UnitGermsStatement`, the fourth conjunct of
   `unitRealization` ([UnitRealizationProof](UnitRealizationProof.md)),
   turns the compact values, the orbit charts and the stability of the
   geometric span under shifts into `Realizes` and the expansion.

## Relation to the source

The statement page [DeformationGerms](DeformationGerms.md) locates the
corresponding arguments in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, II.1.7 and II.4.7, and the method of
Arthur, *The local behaviour of weighted orbital integrals*, §6, behind the
analytic input to `UnitDeformation`. The Lean proof uses no property of
specific groups beyond the hypotheses of the statement.
