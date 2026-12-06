# Restricting smooth fixed-character functions to compact components

`CMHarrisSmoothLevel` consists of smooth rational-invariant adelic functions with the prescribed positive real scalar character, fixed by the indicated finite-adelic subgroup. The compact and Lie algebra actions are the restrictions of right translation and right differentiation to these fixed vectors.

`cmHarrisSmoothComponentRestriction` evaluates such a function in each archimedean frame of `CMHarrisCompactComponents`, at the corresponding finite-adelic representative. The component lattice acts through a rational translate on the real point and a rational translate followed by a level element on the finite point. The two invariances therefore give a function on the left quotient by the component lattice. Its smoothness follows from smoothness on the real slice and the smooth norm-one inclusion in the frame.

Compact equivariance follows by composition of right translations. For a real Lie algebra direction the derivative is taken along the exponential curve, and the coordinate comparison `cmHarris_pointsExp_normOne` identifies that curve with the exponential of the corresponding unitary direction. Complex linearity gives equivariance for the complexified Lie algebra.

This construction uses the finite-index component description encoded by `CMHarrisCompactComponents` and the formulas of `HarrisTaylorCMComponentDifferential`. It realizes on smooth functions the same component evaluation used for automorphic forms in `HarrisTaylorCMComponentAutomorphicFunctions`.
