# The weak term of an induced coefficient with opposite open-cell support

Let \(G\) be connected reductive over a nonarchimedean local field \(F\), let \(P\) be the dynamic parabolic of a cocharacter \(\chi\), and let \(K\) be a compact open subgroup of \(G(F)\). The constant term along \(P\) is taken on tails \(m\chi(t)^n\) for \(t \in F^\times\) with \(t^n \to 0\).

`compactCellInducedCoefficient` pairs a vector in normalized induction and a vector in the induction of the smooth dual, integrating over \(K\) with Haar mass one. Its weak constant term is computed by `weakDynamicConstantTerm_compactCellInducedCoefficient` when the dual section is supported in the parabolic times the opposite compact trace. The theorem takes a smooth functional equal to the integral of the dual section on that trace, admissibility of the inducing representation, and a unitary scalar action of the contracting point and its powers.

The half modulus of a parabolic element in the compact is one. Covariance and invariance of the pairing give the hypotheses of `isDynamicConstantTerm_compactCellCoefficient`. The resulting constant term is the coefficient of the value at the identity and the integrated smooth functional, scaled by inverse gamma. Admissibility makes it right finite. Its exponent along the contracting powers is unitary, so its weak part equals the entire coefficient. This gives the identity-branch coefficient calculation used in Waldspurger V.1.1 (4).

See J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), Proposition V.1.1, proof of (4), pp. 291–292. Registered source `waldspurger-2003-plancherel`, SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
