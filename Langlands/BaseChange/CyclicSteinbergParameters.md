# Specialization of the cyclic Steinberg parameters

`Langlands.BaseChange.CyclicSteinbergParametersStatement` treats the inducing
parameters in Waldspurger V.5 and the evaluated parahoric coefficient in V.6.
With zero-based row \(h\) and position \(k\), the parameter is
\(\zeta^h s q^k\). In the source \(\zeta=\epsilon(\varpi)\) and
\(s=q^{(1-m)/2}\). The Lean regularity arguments allow any \(s>0\), \(q>1\)
and primitive \(r\)-th root \(\zeta\). The parahoric coefficient is a scalar
times the product of \((X_i-qX_j)/(X_i-X_j)\) over \(i<j\) in the same
column block.

The absolute value of a parameter is \(sq^k\). In `parameter_injective`,
equality of two parameters therefore gives equality of the positions, and
cancelling the common nonzero real factor reduces equality of the rows to
injectivity of powers of a primitive root. The same calculation gives
`parameter_eq_q_mul_iff`: a parameter is \(q\) times another precisely one
position later in the same row. In particular, for \(i<j\) in the linear
ordering of all coordinates, the parameter at \(i\) differs from \(q\)
times the parameter at \(j\). This verifies both conditions of V.4 for
the tuple in V.5. Injectivity also makes every difference denominator in
the product nonzero at every permuted tuple.

The permutation `rowRotation` sends a row to the preceding row modulo
\(r\). For its inverse, `parameter_rowRotation_inv` uses \(\zeta^r=1\)
at the wrap and the usual power rule at every other row. This multiplies
every parameter by \(\zeta\). The proof of `parahoricCoefficient_rowRotation`
uses the common-scaling identity for each factor of the product. This
gives equality of the specialized values before and after the shift
used to reindex the diagonal coefficient on p. 872.

In `parahoricCoefficient_eq_zero_of_collision`, the Weyl permutation sends
two adjacent positions in one row into the same column block. These
ordered images index a factor of the product. Pulling them back by the
inverse of the permutation composed with row reversal and a row
permutation gives positions in a single row in reverse order. The first
position is one larger than the second. Its parameter is \(q\) times the
other, so that factor vanishes. The proof uses `Finset.prod_eq_zero`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, *Canadian Journal of Mathematics* **43** (1991),
§ V 3, parahoric coefficient (printed pp. 867–868), § V 4, conditions
(1)–(2) (p. 869), and §§ V 5–V 6, inducing tuple, cyclic row shift, and
diagonal calculation (pp. 870–872). [DOI](https://doi.org/10.4153/CJM-1991-049-5)
