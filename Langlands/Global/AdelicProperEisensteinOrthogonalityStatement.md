# Square-integrable tests of proper-parabolic Eisenstein series

`ProperEisensteinNormOneOrthogonalityStatement` gives the pairing assertion in Delorme’s (4.6), pp. 17–18 of [On the spectral theorem of Langlands](https://doi.org/10.1016/j.aim.2023.109107). For a presented proper parabolic \(P\) of a connected reductive group and a square-integrable inducing form \(\phi\), it takes a pointwise meromorphic continuation of the actual Eisenstein series with domain of holomorphy containing the entire imaginary axis. The continuation agrees with the convergent series for sufficiently regular real part.

The test \(\psi\) is automorphic, invariant under the canonical positive split centre, and square-integrable on the norm-one rational quotient. These conditions express \(\psi\in\mathcal A^2(G)\) in the statement of (4.6). For every imaginary parameter and every central translate \(z\), the conclusion is absolute convergence and zero of
\[
\int_{G(F)\backslash G(\mathbb A)^1} E_P(mz,\phi,\lambda)\overline{\psi(m)}\,dm.
\]
The test has the same value at \(m\) and \(mz\) by central invariance. The integral uses `normOneRationalQuotientHaarMeasure`. The integrand definition is shared with cuspidal pairings and takes a general automorphic test here.

The statement uses any supplied parabolic root presentation and maximal Iwasawa compact. Delorme fixes standard parabolics and a compact in good position. This formulation uses rational conjugation and change of compact as in the comparison of actual Eisenstein continuations. The Lie-centre argument takes place on the norm-one quotient, where rational standardization transports the pairing. In Delorme’s proof the uniform tempered estimate gives continuity of the integral. Moving the adjoint of a derived Lie centre operator to the test annihilator gives a polynomial times the integral equal to zero. Properness gives variation of the central character in relative parameter directions.
