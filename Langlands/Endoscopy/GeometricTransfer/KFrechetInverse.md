# Continuity on Fréchet families in real simultaneous transfer

For the real K-space map of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(ii) p. 95, consider families in the image of continuous simultaneous transfer in fixed Haar coordinates. The argument uses the closed comparison graphs of `Langlands.Analysis.FrechetStages`.

`RealStable.continuous_eval` descends the continuous stable integral on the auxiliary test space to its quotient. The required finite dimension of the chart space follows from local compactness of the group manifold. The evaluation map to the product of copies of $\mathbb C$ is continuous and injective by the definition of the quotient. This proves `RealStable.hausdorff`.

All forms in `KDiagram.rowSpan` are continuous. Its generators compose a stable evaluation with a continuous occurrence map, and finite linear combinations preserve continuity. `ParabolicRows.transpose_eval` therefore realizes any detectable column as the transpose of transfer applied to a continuous form on the elliptic target. This assertion concerns continuous forms without a support condition.

`KOrbital.stages` enumerates the tuples of stage numbers for the finitely many components. For each tuple take the product of the raw Fréchet stages and map it into the invariant quotient using the component projections and the inverse splitting. These maps cover the quotient by componentwise surjectivity of the collection of stages.

Suppose simultaneous transfer is injective. Given a complex linear map $T$ from a Fréchet space to the source, assume its transfer is continuous. Comparing $T$ to a stage map is equivalent to comparing the two maps after transfer. The equality locus in the product of the Fréchet domain and the stage is closed by the Hausdorff property above. `continuous_of_transfer` applies `FrechetStages.continuous_of_closed` to deduce continuity of $T$ and the existence of a single stage whose image contains its entire range.

`lift_projected` assumes the simultaneous image statement. It uses the linear inverse on the range to lift any continuous linear Fréchet family in the projected space. The lift is unique, continuous and represented in one stage. Membership in the stage image means that each value has some raw representative there. The argument makes no continuous choice of raw representatives and asserts continuity of the inverse only on Fréchet families.
