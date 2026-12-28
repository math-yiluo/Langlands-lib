# Computing the split scale from exhibited vectors

The quotient measure used in the split archimedean calculation for AGIKMS v3, §1.7 and Theorem 1.8.1, can be checked on a short list of vectors. `RootBases.VectorVolume` uses a homomorphism from the split rank one group with the specified opposite root images, embedded upper subgroup and compact Weyl element. It requires a singleton spectrum. In the real case exhibit an upper parameter $x$ with
$$c|x|=dr.$$
In the complex case exhibit distinct $x,y$ with
$$2c|\Re x\Im y-\Re y\Im x|=dr^2.$$
Each upper element must be the exponential of an individual fixed weight basis vector in the specified subspace. Here $c$ is the scale from the spectral term, $r$ the fixed basis scale and $d$ the proposed quotient scale. The factor two is the one in `complexScaledMeasure`.

`VectorVolume.real_iff` and `complex_iff` pass to any chart with the same images, compact Weyl element and known list of basis parameters. The change of coordinates in `OppositeImages.of_ranges` preserves real length or unsigned area by `ArchimedeanCompactVolume`. By upper injectivity the transported parameters must occur on the list. A real list has only one index. Two distinct members of the complex list exhaust it, with either order giving the same unsigned area. Conversely, the list itself supplies witnesses.

`SplitWall.vectorVolume_iff` applies these results with the exact list from `SplitRadical.rayBasisExp_eq`. The formulas `real_scale` and `complex_scale` and $r\ne 0$ identify the displayed equations with $q=d$. This requires the fixed root measure on the wall and compactness of both the target and the wall representatives. `RealizedAt.vectorVolume_iff` and `SplitWalls.vectorVolume_iff` use `raySpace_cross_neg` and `target_rays` to put the condition entirely on the negative ray and its opposite in the original coordinates. The equivalence applies to a supplied split realization.
