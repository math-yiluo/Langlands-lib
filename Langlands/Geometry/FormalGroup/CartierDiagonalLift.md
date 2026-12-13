# Lifting a field covector along one diagonal

For a perfect field $k$ of characteristic $p$, `Diagonal.lift i j x` places the
field covector $x$ on the diagonal starting at $(i,j)$. Its entry at $j+t$ is
$x_t X^{1/p^{i+t}}$ in the truncated series ring, and its earlier entries vanish.
The eventual vanishing of the field coefficients gives a full covector.
This is the single diagonal in the series construction motivated by Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter III §5.2, pp. 155–157.

For $i=0$ or $j=0$, `lift_window` computes the lift of a Witt vector reversed
in a window ending at $m$. Extend its coefficients to the series ring, multiply
by the Teichmüller representative of $X^{1/p^{i+m}}$, and reverse at $j+m$.
Indeed multiplication by a Teichmüller vector scales coordinate $n$ by the
$p^n$-th power of its parameter. This follows by splitting off coordinate zero
and using the Verschiebung product formula. The extra initial coordinates when
$j>0$ vanish because $X^p=0$.

A common finite window represents any two field covectors. Thus `lift_add`
follows from distributivity. Scalar multiplication by $a$ on a reversed window
ending at $m$ uses the $m$-fold inverse Witt Frobenius of $a$. Comparing the two
window lengths gives `lift_smul`, namely
$L_{i,j}(\sigma^{-j}(a)x)=aL_{i,j}(x)$ under the same condition on $i,j$.
