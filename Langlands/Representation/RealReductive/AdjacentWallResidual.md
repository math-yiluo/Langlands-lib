# Compact residual formula for adjacent limit traces

Let two limits of discrete series on a connected group satisfying `IsConnectedRealPoints` have compact parameter $\lambda$ and positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$ with $\pm\beta\notin S$. At a rank-one wall point $b$ with logarithm $x$ on the inverse Cayley Cartan, write $N$ for the compact normal, $T$ for the tangent inclusion, and $H_\beta$ for the compact coroot generator. `wallNormalFiber` consists of compact Weyl elements with $j^{-1}N=\pm H_\beta$.

For $D$ the `compactWallResidualDenominator` of $S,\beta$, define `compactWallResidualTerm` by
\[
 F(y)=\frac{|D(y)|}{D(y)}e^{\lambda(y)}.
\]
`RealCartanRootTriple.adjacentLimitWall_residual` gives the following formula on the split ray $g=b\exp(z+tH)$ with split coroot $H$, for all sufficiently small tangential $z$ and all $t>0$. Here $q$ is half the difference of the dimensions of the noncompact subspace and the Lie split component.
\[
 \sqrt{|D_G(g)|}\,(\Theta_1(g)+\Theta_2(g))
 = -2(-1)^q\sum_{j^{-1}N=\pm H_\beta} F(j^{-1}(x+Tz)).
\]

The proof starts with `adjacentLimitWall_discriminant` and absorbs the determinant and orientation using `compactWallPhase_mul_jumpSum`. At zero displacement the directional phase agrees with $|D|/D$ by the root period and `compactDirectionalPhase_eq_residual`. It is nonzero by transport from the compact normal, whose derivative has the same norm as the nonvanishing split derivative.

To vary the displacement, conjugate the product defining $D$. Imaginary-valued roots, the sum of the positive roots and $e^{\beta(y)}=1$ give $\overline{D(y)}=(-1)^{|S|}D(y)$. The square of $|D(y)|/D(y)$ is therefore constant wherever the denominator is nonzero. Continuity excludes the opposite sign near zero. `eventually_wallResidual` takes a common neighborhood over the finite set of contributing Weyl elements. Substitution then gives the displayed formula.
