# The two-test splitting on the original orbit

This is the face-integral form of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.1(e), p. 62. It isolates the splitting step preceding parabolic descent in III.3(d).

For a face $Q$ the weight `faceArthurOne` uses the heights $H_{Q\cup S}$, with $S$ running through chambers of the Levi root system of $Q$. The integral `faceWeightedJ` multiplies a test value on $T_X\backslash G$ by this weight and integrates with the ordinary quotient measure and the factor $|D^G(X)|^{1/2}$. It still uses a test on the ambient Lie algebra.

`PairSplittingStatement` asserts existence of regular displacements. Every such displacement $D$ selects a pair of faces $(Q_1,Q_2)=D(L,K)$ for each contributing pair of Levi spaces. For all $x,y$ the two-variable weight is

$$
v_M(x,y)=\sum_{L,K}d_M^G(L,K)\,v_M^{\overline{Q_1}}(x)\,v_M^{Q_2}(y).
$$

Here $\overline Q$ negates all roots of $Q$. The coefficient and section are `GMFamily.dCoeff` and `SplittingFaces.pair`. The displacement is independent of the points and tests.

Over a nonarchimedean local field of characteristic zero, take a connected reductive group and a regular $X$ whose full rational stabilizer lies in the specified Levi. The face weights descend continuously to the stabilizer quotient. Their products with orbit tests are absolutely integrable. Replacing each weight in the displayed identity by the corresponding normalized integral gives the asserted formula for `regularWeightedPair`, using the first test on $\overline{Q_1}$ and the second on $Q_2$. Identification of these integrals with descended tests on the two Levi algebras is a separate step.
