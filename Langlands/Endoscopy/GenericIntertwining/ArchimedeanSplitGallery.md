# A gallery of real and complex split steps

This is a conditional archimedean case of the reduction in AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. The normalized operators and their Whittaker comparisons are constructed from separate data on the ambient group and on smaller groups.

## The data at a wall

`SplitWall` is indexed by the source and target parabolics, lift, coefficient representation and functional, the two Jacquet cells, integration measure, spectrum, argument vector and relative scale. Its real and complex constructors use an inner split radical in the zero Levi of an outer parabolic. The ambient lift must be the lift of this inner step on the refinement, and the coefficient must be the corresponding refinement coefficient. Both Jacquet cells must be the original full cell in `MinimalCells`. The spectrum is the single character of the compact action at grade one and the argument vector is `ambientAxis`. The constructors require exact identifications, including the representative and the functional. They assume inner `ReflectedTests` and do not require a Whittaker comparison.

For the pushed-forward inner measure $\mu$ and an arbitrary integration measure $\eta$, the scale index is the selector `quotientScale μ η`. `SplitWall.comparison` assumes $\eta$ is nonzero, finite on compact sets and satisfies `MeasureLaw`. Under these hypotheses the selector gives the positive ratio $q$ with $\mu=q\cdot\eta$. For purely imaginary $t$, assuming `CuspidalJacquetExistence`, the theorem applies [ArchimedeanSplitScale](ArchimedeanSplitScale.md) to both cases. With any $k\in\mathbb C^\times$ multiplying the pinned factor the correction is $R_L(t(H))\,q/k$, where
$$R_L(z)=\prod_{(n,b)\in L} b.\mathrm{grade}.\mathrm{ratioAt}(nz).$$
The definition uses a list product with multiplicities. Only the singleton case of this formula is used for the two constructors.

## Passage to the gallery

For each oriented chamber crossing, `RootSpectrum.SplitWalls` requires a choice of two labels in the respective chambers with a split description of their ratio lift. The measure is the one given by the common root bases. The relative scale $q_\alpha$ must depend only on the direction for these choices. With $k_\alpha\in\mathbb C^\times$ multiplying the pinned factor, `splitWeight` is defined for all initial parameters $t$ by
$$R_{L_\alpha}(t(H_\alpha))\,q_\alpha/k_\alpha.$$
For both gallery theorems assume $r\ne0$ for the root measure scale, $\sigma$ irreducible unitary, $\operatorname{Re}t(X)=0$ for every $X$, and `CuspidalJacquetExistence`. The parameter transported to the first label evaluates on `axisAt` as the initial parameter on $H_\alpha$. Using $r\ne0$, `RootBases` supplies the measure law, nonvanishing and finiteness on compact sets. Given a normalization of the integral system, `SplitWalls.comparisons` specializes the integral comparison to the operators of the pinned system.

`SplitWalls.atLabel` uses the unnormalized ambient wall tests, the Cartan pairing of bases and the trace directions to construct this system. Assume also minimal induction, a nonzero continuous inducing form $\ell$, generic cells at every label and compatible translations within chambers. Then [ArchimedeanGalleryEquations](ArchimedeanGalleryEquations.md) gives nonzero entire Jacquet families and regularity of the pinned operator at $t$. For any label $j$, with $jt$ the transported parameter and $I$ the directions crossed from the base label to $j$, the equation is
$$\Big(\prod_{\alpha\in I}\mathrm{splitWeight}(t,\alpha)\Big)\Omega_j(jt)(N_j(t)F)=\Omega_{\mathrm{base}}(t)(F).$$
The scalar cancellation for a particular stabilizer and the realization of the split descriptions are separate requirements. This construction does not treat a wall with a nonsplit rank-one group.
