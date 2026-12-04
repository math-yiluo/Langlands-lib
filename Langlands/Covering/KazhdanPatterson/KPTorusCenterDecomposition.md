# The diagonal center as scalar times power coordinates

Let \(H\) be a skew bimultiplicative pairing on an abelian group \(U\)
with values in a commutative group killed by \(n\). Suppose its radical
is \(U^n\). `mem_torusRadical_iff_scalar_mul_powers` characterizes the
radical of the Kazhdan–Patterson torus commutator with parameter \(c\)
on \(U^r\). Its elements are exactly the tuples \((\delta v_i^n)_i\) for
which the common scalar satisfies \(\delta^{r-1+2rc}\in U^n\).
The subgroup `torusScalarPowerSubgroup` takes the preimage of \(U^n\)
under this scalar power map and multiplies its diagonal image by the
coordinate power subgroup. `torusRadical_eq_scalarPowerSubgroup`
identifies that subgroup with the commutator radical.

The coordinate test for the commutator takes
\(\delta=(\prod_i t_i)^{2c+1}\). Each ratio \(\delta/t_i\) is in \(U^n\).
In the quotient by \(U^n\), the determinant of \(t\) is therefore
\(\delta^r\). The definition of \(\delta\) gives
\(\delta=\delta^{r(2c+1)}\) in the same quotient, which is the scalar
condition. Conversely, the constant tuple for such a scalar is in the
radical by the constant-tuple commutator formula. The power tuple is
in the radical because the coefficients are killed by \(n\).

For the Hilbert symbol over a local field the scalar condition is that
of the ambient center. This accounts for the two factors in
\(\widetilde H_n\widetilde Z\) in the source description of the center
of the covered torus.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
59 (1984), §0.3, the commutator on p. 55 (PDF p. 22), and §I.1, the
covered torus center on pp. 57–58 (PDF pp. 24–25). The ambient scalar
condition is in §0.1, p. 42 (PDF p. 9).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
