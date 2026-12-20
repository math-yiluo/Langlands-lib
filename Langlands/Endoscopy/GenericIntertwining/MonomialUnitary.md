# The unitary root and the two monomial grades

This is the specialization of the graded formula `ArthurLine.shahidi` to the multipliable root in AGIKMS, arXiv:2410.13504v3, §1.7 p. 25, §2.6 pp. 49–54 and Proposition 2.7.4 pp. 60–62. The calculation uses the nonarchimedean unitary coefficient and normalization of `SU21.CoefficientStripProof` and `SU21.NormalizationProof`.

Use finite extensions $A\subseteq F\subset E$ in a common closure, with $E/F$ quadratic. Write $\psi_F$ and $\psi_E$ for the successive trace pullbacks of a nontrivial unitary additive character $\psi$ of $A$. The measures of $A,F,E$ are self-dual for the respective characters. On the trace-zero line use the self-dual measure for the pairing in `LineSelfDual`. The inducing characters $\chi$ of $E^\times$ and $\tau$ of $E^1$ are unitary, and $\eta$ is the sign of the norm subgroup of $F^\times$.

For the only reduced root, `unitary_weyl` identifies the contribution with

$$
 W(\psi)=\lambda(E/A,\psi)^2/\lambda(F/A,\psi).
$$

`unitaryGrades` takes the characters $\kappa(x)=\chi(x)\tau(x/\bar x)^{-1}$ over $E$ and $\rho=\chi|_{F^\times}\eta$ over $F$. `unitary_product` evaluates the induced gamma factors at $s$ and $2s$, respectively. The character in those factors and the constants in the Weyl product can be specified independently.

`unitary_coefficient` uses $\bar\psi$ in both places as in (S1′). The rank-one representative for the opposite pinning equals the original one by `SU21.w_negative_pinned`. The functional uses the original trace character. Transitivity of trace identifies the self-duality hypothesis for the top measure. The induced calculation in `SU21.normalization` then identifies the product divided by $W(\bar\psi)$ with

$$
 \lambda(E/F,\psi_F)^{-1}
 \gamma_E(s,\kappa,\psi_E)\gamma_F(2s,\rho,\psi_F).
$$

This gives `SU21.IsLocalCoefficient`, including the equation on continued images of entire sections. In $0<\operatorname{Re}(s)<1/2$, `SU21.coefficientStrip` gives nonvanishing and uniqueness on all sections for the actual intertwining integral. Finally, uniqueness of the denominator in `SU21.normalization` proves that with the same two conjugate grades, (S2′) gives a local coefficient exactly when $W(\psi)=W(\bar\psi)$.
