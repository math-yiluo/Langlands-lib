# The trace Casimir at a compact Cartan parameter

`compactCartanCasimirValue` is \(\langle\lambda,\lambda\rangle-\langle\rho_\Delta,\rho_\Delta\rangle\), evaluated with the root pairing on the compact Cartan. This is the compact Cartan case of Knapp, *Representation Theory of Semisimple Groups* (1986), Lemma 12.28, printed p. 463.

`rho_re_eq_zero` takes real parts of the sum of the positive compact Cartan roots and shows that \(\rho_\Delta\) is imaginary valued.

`traceCasimir_value_of_compactCartanParameter` proves that every highest-weight witness for the infinitesimal character at a purely imaginary \(\lambda\) gives this value on `traceCasimir`. For the highest weight \(\mu=\lambda-\rho_\Delta\), the complex trace dual is \(-i(1\otimes H_\mu)\) by the coroot identity. The ordered basis of the complex Lie algebra has one vector for each positive root, all annihilating the witness. The highest-weight Casimir formula therefore gives \(\langle\mu,\mu\rangle+\langle2\rho_\Delta,\mu\rangle\). Symmetry of the pairing cancels the two mixed terms.
