# Norm growth under positive-root shifts of a compact Cartan parameter

`rootPairingLeft` bundles the root pairing with a fixed second argument as a real-linear functional. On a subalgebra of \(\mathfrak k\), `rootPairing_comm` derives symmetry of the root pairing from symmetry of the trace form. The coroot vector of a form with nonzero imaginary part is nonzero, so positivity of the negative trace form gives `rootPairing_self_pos_of_im_ne_zero`.

In `rootPairing_self_lt_add_sum_positive`, let \(Q\) be the sum of a nonempty list of roots from the positive system. Evaluating \(Q\) on the real chamber element gives strictly positive imaginary part. Dominance gives \(\langle\lambda,Q\rangle\ge 0\) by evaluating the same sum at the coroot vector of \(\lambda\). Expanding the pairing of \(\lambda+Q\) with itself gives the strict inequality.

This is the positive-root norm estimate used in comparing Casimir eigenvalues in the singular translation argument of Knapp, *Representation Theory of Semisimple Groups* (1986), §XII.7, printed pp. 462–464.
