# Subsystems of a cycle in the geometric row

`DescentFitsStatement` is a derived formulation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.1,
pp. 377–379 and III.6.2, p. 382. Given a realized geometric row, a valid cycle
reduction of a component $i$ of the second diagram, and a positive-cost
profile $k$ for the actual scales on $i$, its first system occurs within
the bounds of `DescentRank.Fits` for the recorded host. The number of
copies is the relative index of the stabilizers in this reduction.
If `Reduction.Saturated` holds for this same $k$ and the ambient simply
connected dimension, the conclusion is `FullConfiguration` on the entire
row. In particular the first system sees every absolute twist orbit.
