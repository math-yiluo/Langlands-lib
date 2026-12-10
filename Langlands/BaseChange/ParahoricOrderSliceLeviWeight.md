# The constant-term weight as a function of block orders

Let \(F\) have residue cardinality \(q\), and let \(B\) be a composition
of \(n>0\) with block sizes \(n_i\). For a Levi element \(\ell\), put
\(d_i=\operatorname{ord}(\det\ell_i)\).
`parahoricOrderSliceLeviWeight_eq_orderWeight` identifies the half modulus
times the reciprocal upper-block left multiplication determinant with
\[
  \sqrt{q^{\,\sum_i(n-n_i)d_i}}.
\]
The square root is real and positive before coercion to \(\mathbb C\).

The proof squares both nonnegative real weights. For each upper block
\(i<j\), the modulus contributes
\(\lvert\det\ell_i\rvert^{n_j}/\lvert\det\ell_j\rvert^{n_i}\) and the squared
reciprocal determinant contributes \(\lvert\det\ell_i\rvert^{-2n_j}\).
Replacing each absolute value by the residue cardinality to the negative
order gives \(q^{d_i n_j+d_j n_i}\). Summing those exponents counts the
size of every block distinct from \(i\) exactly once in the coefficient
of \(d_i\).

This is the Jacobian and half-modulus calculation in J.-L. Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires: un
lemme fondamental*, Canadian Journal of Mathematics 43 (4) (1991),
852–896, Lemma IV.4, p. 866.
