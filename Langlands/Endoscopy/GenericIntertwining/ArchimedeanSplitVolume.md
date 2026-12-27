# Measuring a split wall in a root basis

The split reduction of the comparison in AGIKMS v3, §1.7, Theorem 1.8.1 and §§2.1–2.3 uses both a quotient measure and the measure in the rank-one Fourier calculation. This is a derived change-of-variables formula for those two normalizations in `SplitRadical`. It applies to the ambient lift of a minimal inner parabolic with the chart's Weyl representative.

The parameter list `basisParam` is the target inversion basis pulled back along `integrationCoord`. Its enumeration uses the real dimension of the field. `exp_basisParam` identifies the upper-root group elements at these parameters with the exponentials of the actual basis vectors.

Let $r>0$ be the scale per real dimension of `RootBases.rootVolume`, and $n$ the real dimension of the field. `quotientScale_volume` computes the ratio of the ambient chart measure to this root volume. It tests the measures on the image under `expDomain` of the inversion basis parallelepiped. The normalization of `Basis.addHaar` gives the denominator $r^n$. By `ambientMeasure_eq_map` the numerator is the field measure of the parallelepiped spanned by `basisParam`. Both measures are nonzero, finite on compacts and satisfy the quotient measure law, so `quotientScale_eq` identifies their relative scale from this test.

For a real parameter $x$ the test set in the field is the unoriented interval from zero to $x$. For complex parameters $z_0,z_1$ the proof evaluates the determinant in the real orthonormal basis $(1,i)$. The scaled measures from `ArchimedeanScaling` are $c$ times real Lebesgue measure and $2c$ times planar Lebesgue measure. Thus `real_scale` and `complex_scale` give respectively

$$
  \frac{c|x|}{r},\qquad
  \frac{2c\,|\Re z_0\Im z_1-\Re z_1\Im z_0|}{r^2}.
$$

These formulas concern positive measure scales. The constants multiplying pinned spectral factors in `ArchimedeanSplitConstants` are separate complex units.
