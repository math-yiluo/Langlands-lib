# Computing a quotient scale in a reference chart

This is a geometric criterion for the split steps in the reduction of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3, with the measure and normalization issue of §1.7. Fix real bases $B$ of the weight spaces and a nonzero common scale $r$. A reference chart is a homomorphism from the real or complex special linear group of degree two. Its upper parametrization is an embedding, its upper and lower images are the specified groups, and its Weyl element belongs to the maximal compact subgroup. The two groups for a crossing of $\alpha$ are the exponential images of the rays $-\alpha$ and $\alpha$, in that order.

`RootBases.parameters` selects the nonzero upper parameters of a chart whose group elements belong to `B.basisExp`. `ReferenceVolume` requires one reference chart in which the following volume test holds, with $c$ the field measure scale of the single term in the wall spectrum and $d$ the proposed quotient scale.

* Over $\mathbb R$, every selected $x$ satisfies $c|x|=dr$.
* Over $\mathbb C$, every pair of distinct selected parameters $x,y$ satisfies $2c\,|\Re x\Im y-\Re y\Im x|=dr^2$. The factor two comes from the complex field measure.

The predicate is false for spectra without exactly one term. The test uses neither the character nor the height of this term. It does not assert existence of a reference chart or of any split wall.

The comparison of the two root images gives a real-linear equivalence of upper parameters preserving the upper group elements. It carries selected parameters to selected parameters. By `ArchimedeanCompactVolume` it preserves absolute value over the reals and unsigned area over the complex numbers. Thus `ReferenceVolume.real` and `.complex` transfer the test to any chart with the same images and compact Weyl representative.

For `SplitWall.scale_eq` we use the chart transported by the target label from `ArchimedeanRayVolume`. The parameters of the inversion basis are nonzero, since the coordinate is a linear equivalence, and distinct by `basisParam_injective`. They are selected by `targetChart_basis`, so the volume tests apply to all parameters needed in `real_scale` and `complex_scale`. Cancelling $r$ or $r^2$ gives $q=d$. For a realized crossing both representatives belong to the maximal compact subgroup and `target_rays` gives the required images. `SplitWalls.exists_wall` then gives `SplitWalls.scale_eq` for each root direction. In particular the unit tests $d=1$ suffice for equality of the two measures at the level of their relative scale.
