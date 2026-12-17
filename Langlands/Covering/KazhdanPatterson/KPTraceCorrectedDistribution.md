# Covering weights on the corrected discrete index

`CorrectedPlaces.WeightFormula` relates the trace in an automorphic summand to the prescribed local distributions in the setting of the spectral comparison of Flicker and Kazhdan (1986, §20). Let $X$ belong to the corrected index with central action $\Omega$. Let the tensor have the corrected units outside $V$ at finite places and the projected, scaled factors of $g_y$ at $y\in V$. For any `ArchBlockValue` $u$ and any `kpTraceTensorOperator` $R$ for this tensor, the formula reads

$$
\operatorname{kpDiscreteTraceWeight}(A,R,X)
= s\left(\left(\prod_{y\in V} \operatorname{kpIsotypicCharacter}_y(X)(g_y)\right)u\right).
$$

The product tests the original $g_y$. This keeps the factors from central projection and local normalization out of the variable tests.

`CorrectedPlaces.exists_weightFormula` obtains a common $s\ne 0$ given the realization, a nonzero covering normalization, the cutoffs, Haar data, positive local scales and the specified local homeomorphisms. First `TensorAverages.exists_normalizedBlock` enlarges the exceptional set so that all remaining units are normalized. `exists_distributionBlock` provides finite charts and a common multiplier $k$ for the selected product. At every remaining finite place tameness gives a compact open lifted level, `outsideLine` gives the local fixed line and `Units.outside` gives the tensor restrictions. The central compatibility in `RealizesTensor` identifies the quotient character. Applying `exists_blockScale` and multiplying its scalar by $k$ proves the formula simultaneously for all the allowed quotient measures, summands and tensors. The formula still assumes the archimedean value and the operator realization.
