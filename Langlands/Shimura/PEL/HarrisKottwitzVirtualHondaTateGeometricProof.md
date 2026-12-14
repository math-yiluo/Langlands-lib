# Realizing the rational polynomial on a geometric twist

`virtualGeometricOccurrence` proves `VirtualGeometricOccurrenceStatement`.
The power decomposition `virtualReferencePower` writes $g^s=\pi t$ in
$K[\gamma]$, with $s>0$. Choose a complex embedding of this number field.
Transport the power relation and the integrality of $dt$ and $dt^{-1}$
for the common denominator prime to $p$ along this embedding.

Apply `virtualFiniteOccurrence` over `GaloisField p r` with the assumed
Honda–Tate theorem, the embedded Weil number and the residual unit. Its
annihilator implication applied to the minimal polynomial of twisted
Frobenius shows that the embedded $g$ is a root. `virtualFiniteFactor`
then gives an abelian scheme with the required minimal polynomial over
the same field. `virtualFiniteBaseChange` produces the geometric twist
at the chosen place. The induced map on rational endomorphisms is
injective, so nontriviality persists. Invariance of minimal polynomials
under this injection and under the original complex embedding gives
the equality over $\mathbb Q$.
