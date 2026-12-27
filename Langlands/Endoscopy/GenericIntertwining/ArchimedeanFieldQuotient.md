# Field factors and root coordinates for the quotient integral

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.1 (p. 16) fixes the character $\psi_F$ and the character obtained by composing it with the trace. Section 1.2 (p. 17) uses the splitting vectors and the self-dual measure on $F$ to specify Haar measure on $T^\circ$-stable subgroups of the Borel radical. The integral in §1.7 uses the quotient by the intersection of the two radicals. This module converts a choice of fine real root frames and a uniform field scale into the conventions of `ArchimedeanWallQuotients` and `ArchimedeanCoordinateQuotient`.

## Input coordinates

Supply the real bases `A` in the fine root spaces, using the splitting coordinates on positive roots. A complex parameter has two real coordinates, its real and imaginary parts. For a split part included in the fine one by `hs`, form `C = A.fromSplitting hs`. The construction uses `A.paired` to replace the negative bases by the differential Cartan images of the positive ones, then `RootBases.coarsen` to group the vectors by restricted weight. `fromSplitting_positive` shows that a positive vector transported into the inversion space by the target lift `b` occurs in its basis without rescaling. `cartanPaired_fromSplitting` proves the pairing for the coarser roots.

This is a construction **from** the fine frames. It does not choose nonsimple root vectors from simple pinning vectors or identify a particular matrix basis with a pinning. It works for different fine frames and quantifies their effect on the integral.

## Absolute and relative scales

With the conventions of `ArchimedeanTateScalar` and `ArchimedeanWallMeasuredNormalization`, `C.rootVolume r b w` applies one scale per real coordinate of the entire inversion space. Write $d$ for its real dimension. Both formulas compare to the Lebesgue measure of the chosen basis.

* Over the reals take `RootSpectrum.realScale a` for the character with parameter $a\ne0$. Relative to ordinary Lebesgue measure the factor is $(\sqrt{|a|})^d$.
* Over the complex numbers use `RootSpectrum.complexLebesgueScale a` for the trace character with parameter $a\ne0$. The scale is $\sqrt{\|a\|}\sqrt{2}$. For $d=2m$ the factor is $(2\|a\|)^m$. The factor $2^m$ already occurs at the standard character. `RootSpectrum.complexScale a` accounts for only the change from that character.

For mixed coordinates over the reals the frame must already incorporate any fixed factors at the standard character, or one must account for them separately. For example, AGIKMS §2.7 (pp. 56, 60) uses a complex trace parameter and an imaginary parameter with pairing $\beta(it,is)=-ts$. The trace plane contributes $2|a|$ and the line contributes $\sqrt{|a|}$. Thus in raw real coordinates the density is $2|a|^{3/2}$, of which `realScale` supplies $|a|^{3/2}$. The extra two is a property of the standard-character coordinates.

`real_rootVolume` and `complex_rootVolume` use `rootVolume_mul` and the square-root identity. These are volume computations with the indicated field measures, independent of Fourier inversion. For same-Levi walls with identity representatives, `splitting_wall` applies `wallVolume_forward`, `wallVolume_backward` and `reverse_expVolume`. It identifies the forward and reverse measures with the exponential charts of the inner radical and its Cartan image, both scaled by $r^d$.

## Changing coordinates

For any chart basis $D$, write the inversion frame in $D$ coordinates, in the order given by the basis index equivalence. `coordinateRatio` is the inverse absolute determinant of this matrix. It is positive by invertibility. `rootVolume_eq_smul_coordinateQuotient` applies the identity map in the linear change of variables theorem to prove that the specified root volume equals this factor times the volume in $D$ with the same field scale. For ratios of lifts `rootVolume_ratio` identifies the former measure with `RootBases.quotient`, so `RootBases.productChart` applies with these absolute scales.
