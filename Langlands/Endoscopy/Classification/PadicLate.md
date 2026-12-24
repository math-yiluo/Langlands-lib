# The late steps on a local Weil group

Fix a $p$-adic field $F$, a local system $L$ over $W_F$ and comparisons $C$. In `PadicLateStatement` set $D$ to `L.lateComparisons C` and $A$ to `L.componentClaims D`. Thus the late hypothesis is [the extracted global character comparison](LateStages.md), and the tempered criterion is the [component criterion](ComponentSystem.md). The models of the classical groups and their general linear factors have group universe $u$, that of $F$, and representation universe $\max(u,h)$.

## Tempered parameters

The first conclusion is independent of any global comparison. For one tempered parameter, ECR1 and `PadicTests` imply component temperedness and unitarizability of the model at every occurrence. The tests are as follows.

* Away from an abelian identity subgroup of index two they require the matrix coefficient condition modulo the full center.
* With such a subgroup they require compactness of that subgroup or an identification of the index with the split binary orthogonal index and [principal transfer on torus translates](BinaryTransfer.md) for the transported parameter. In the split alternative the transfer assumption includes coordinates and a trace calculation. ECR1 is used separately.

## At standard degree $N$

`PadicLateSources` supplies these tests on the tempered range using `A.Below G`, the conclusions at strictly smaller degree. With `A.AllParameters G` also available, it supplies two further inputs.

* On non-tempered parameters of positive degree with distinct good blocks, `EarlierInput` supplies the discrete realization and the earlier restricted global comparison on the same fibre. See [LateComparison](LateComparison.md) for the auxiliary tests, multiplicities and restrictions.
* On the remaining non-tempered parameters outside `DistinctGood`, the inputs are [residual induction](ResidualInduction.md) and `TowerStrings`. The latter uses a [tensor catalogue](TensorCatalog.md) over the Weil group of a $p$-adic field $E$ and a determinant-compatible supercuspidal map. The [two strings](BlockStrings.md) of each block must give the general linear representation of the **given** local operators up to the specified identifications. In an application $E$ is the base field for the ordinary towers and the extension field for unitary groups. The statement uses the catalogue identifications and does not characterize $E$ by a uniqueness property.

For each $G$ of this degree, the tempered relations and multiplicity freeness, under `A.Below G`, now imply `A.TemperedStage G`. The two implications `L.ComponentLateSteps D G` require only `A.Below G` and `A.AllParameters G` for the late input, then these hypotheses and the late input for unitarity. No final spectral comparison at this degree or exhaustion formula enters these implications.

If the sources are given at every degree, `A.Below G` and `A.AllParameters G` yield both the late input and unitarity for every $G$. This includes every occurrence at the [mixed plane](MixedPlane.md) of $\mathrm{SO}_5$, outside both the tempered and co-tempered ranges. The result is conditional on the specified inputs. In particular it does not establish the global comparison, the split trace calculation, or the realization of the parabolic and general linear data for any specified system.

The order of the comparison and induction is drawn from Arthur, *The Endoscopic Classification of Representations*, Proposition 2.4.3 and §7.4, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §§8.4–8.5. For the local conventions and the postponement of unitarity see Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6, Remark 1.10.6 and Example 4.4.1. For Speh positivity see Tadić, *Classification of unitary representations in irreducible representations of general linear group (non-archimedean case)*, Appendix, Theorem A.8. The formulation on this table and the criteria for supplying the local inputs are derived here.
