# Even coordinate monomials and the spin trace pairing

For a finite subset $S$ of even cardinality in the $m$ coordinate indices,
`realSpinBasis m S` is a spin element $b_S$. Its Clifford unit is the
reversion of the basis monomial $E_S$ in the orthogonal coordinate basis.
Writing $\tau$ for `realSpinTrace m`, `sum_realSpinTrace_basis` proves

$$\sum_{|S|\text{ even}} \tau(x b_S)\,\tau(b_S^{-1}y)=\tau(xy)$$

for any spin elements $x,y$. This finite sum is useful for combining two
trace factors inside convolution integrals.

The construction takes coordinate vectors in sorted order in a reflection
word. Its Clifford product is in reverse order. Each vector has quadratic
value one, giving reversion norm one. Even length gives both the grade
condition and determinant one, and the reflection word conjugation identity
gives the vector action.

By the Clifford scalar pairing, $\tau(b_S x)$ is the $S$-coordinate of the
unit of $x$. Odd coordinates vanish because the grade involution fixes
that unit and acts by $(-1)^{|S|}$ on $E_S$. Cyclicity and invariance under
inversion turn the two factors in the displayed sum into the coordinates
of the units of $x$ and $y^{-1}$. The full coordinate pairing is therefore
$\tau(x^{-1}y^{-1})$, which is $\tau(xy)$ by the same trace identities.
