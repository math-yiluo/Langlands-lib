# The split root subgroups at an adjacent pair of chambers

`ChamberRay` specifies an identity representative and a `SplitRay` on the two exponential sets for the inverse and forward lifts, in that order. This is an internal geometric step toward the rank one comparisons in AGIKMS v3, Theorem 1.8.1 (p. 27) and §§2.1–2.3, with the representative conventions of §1.7 (pp. 24–25).

`SplitRay.toChamber` starts with a chart in the original split directions. The hypotheses specify a positive direction and equality of the second positive set with the crossing of the first. The identities `rayExp_cross` and `rayExp_cross_neg` identify the two images since both chamber lifts have representative one. The chamber lift identifies the split parts and the Levi actions by the identity. This keeps the diagonal, including the factor two in the complex case, and the weight on the chosen form.

`RayChart.rootMap` gives the rank one homomorphism conditions of `Wall.RootMap` for either field. Each reverse space lies in the target nilradical by its intersection definition. Exponentiation therefore sends it into the target radical subgroup. Applying this to the inverse and forward lifts gives the upper and lower inclusions respectively. No volume comparison or continuation is assumed or concluded here.
