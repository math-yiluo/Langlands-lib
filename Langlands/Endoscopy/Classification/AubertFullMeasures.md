# Full and ordinary centralizer volumes

These constructions address `PrincipalCuts.FullMeasures` from `LocalPrincipalVolumes` and `Stable.TorusMeasures` from `SimultaneousTransfer.RegularDetection`. Both ask that specified topological isomorphisms preserve the stabilizer Haar measures. We show this for every topological group isomorphism between the corresponding stabilizers.

For a torus over a nonarchimedean local field the common rational character norm kernel is compact by `Plancherel.torusNormKernelCompactness`, open by `isOpen_rationalCommonNormKernel` and contains every compact subgroup by `compactSubgroup_le_rationalCommonNormKernel`. The neutral centralizer in a strong regularity model is a torus. Its rational points embed by the closed immersion of the neutral component followed by the closed immersion of the represented centralizer. This gives `neutral_compactPart`. The full rational stabilizer is abelian and the quotient by the neutral subgroup is finite, as used in `AubertMeasures`. The closed subgroup argument in `AubertCompactCore` gives `full_compactPart`.

`OrbitalMeasures.normalized` uses `Counting.Pair.normalized` at each point, preserving the component counting normalization and the original ambient measure. Since the compact part now has volume one at every point, `OrbitalMeasures.fullMeasures` follows from `HasCompactPart.preserves`.

For the ordinary chart, `Rational.Ordinary.full` identifies the stabilizer in the stable integral with the entire rational centralizer. Normalizing its mass on the compact part preserves the ordinary chart conditions and gives `Rational.Ordinary.torusMeasures`. If the original stable datum is coherent, the same conjugators establish coherence after normalization.

These are choices of measure on the individual groups. Compatibility across a norm diagram, in particular `NormData.LocalTransfer`, requires a separate comparison of the two local Haar measures. No invariance of matching under separate rescalings of the two groups is asserted.
