# Passing the one-dimensional bound to a full orbit

`openOrbitImage` starts with a compact open neighbourhood $B$ of $x$ contained in $U$. Write $S=e(Z)$. The saturation $W=SB$ is open. Since $B$ is open, $SB=\overline{S}B$, and this product is closed by compactness of $B$. Thus the argument applies even when $S$ is not closed. The sets
$$
U_y=\{a\mid yay^{-1}\in W\}
$$
are clopen and centrally invariant. They cover $O$ and meet $X$ only in $O$ because $W\cap X\subset D$. Hence their union removes exactly $O$ from $X$, leaving a closed complement.

The theorem `orbitPatch` supplies a common line for tests supported on $D$ within $X$. If a test is supported on $U_y$ within $X$, its pullback under $a\mapsto y^{-1}ay$ is supported on $D$ within $X$ and has the same image under $q$.

For $f$ vanishing on $X\setminus O$, take a compact set meeting each central orbit in the nonzero locus. Its intersection with $X$ and the nonzero locus is compact since the zero locus is open. A finite subcover of this intersection by the $U_y$ covers every nonzero point of $f$ in $X$ by central equivariance. Induct on the finite family. Cut off the part of $f$ on one $U_y$ by its indicator and subtract that part from $f$. This preserves local constancy, central equivariance and compact support modulo the centre. The remaining family covers the nonzero locus of the difference in $X$. At the empty family the test vanishes on $X$, so its image is zero. Adding the scalar multiples proves the assertion.
