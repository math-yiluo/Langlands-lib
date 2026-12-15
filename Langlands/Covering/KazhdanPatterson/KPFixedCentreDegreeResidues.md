# Residues of the KP lattice

Let the rank be $r+1$, let $n>0$, and put $m=(r+1)-1+2(r+1)c$ and $d=\gcd(n,m)$. The equivalence `kpWhittakerResiduesEquiv` sends the class of $x$ to

$$
\bigl(x_0 \bmod (n/d),\ (x_{i+1}-x_0 \bmod n)_{0\le i<r}\bigr).
$$

This is an elementary consequence of the congruences defining `kpWhittakerLattice` in `KPWhittakerOrbitQuotient`. Subtraction shows that all coordinates of a lattice vector are congruent to the first modulo $n$. Thus the sum of coordinates is congruent to $(r+1)x_0$, and the remaining congruence is $n\mid m x_0$, equivalently $n/d\mid x_0$. Substitution gives the converse. Applying this criterion to a difference proves that the residue map descends to the quotient and is injective. To lift residue data, choose integer representatives for the first coordinate and the differences, then add the first representative to each difference.

Since $d\mid n$, the modulus $n/d$ is positive. Counting the two factors gives `card_kpWhittakerLatticeQuotient_mul_centerDegree`, the identity $|Q|d=n^{r+1}$ for the quotient $Q$. This extends the count in `KPTameTorusDegree` to arbitrary centre degree.
