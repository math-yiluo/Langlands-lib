# Reflection from Frobenius matrices and conductor exponents

This supplies a local-factor criterion for `ArthurNormalization.ReflectedPair`,
used in the nonarchimedean specialization of AGIKMS v3, §1.7 and Theorem
1.8.1. The conductor and Euler formulas are those of Tate, *Number theoretic
background* (1979), (3.4.5) on p. 15 and (4.1.6) on pp. 20–21.

For any intermediate field, `pairL_reflection` assumes entrywise conjugate
matrices for the two geometric Frobenius operators on inertia invariants in
the kernel of monodromy. Passing conjugation through the determinant of
$1-q^{-s}\Phi$ proves $L_B(\bar s)=\overline{L_A(s)}$ for the chosen
reciprocal representatives. This uses the same matrix comparison as
`CoTempered.ReflectionAdjoint.ConjugateMatrices`. Values at poles are
understood only as values of the totalized representatives.

For the bottom intermediate field `ConductorExponent.base F`, let $P$ be
a finite-inertia presentation of the underlying Weil representation, with
surjective inertia restriction. The rational `fullExponent` is

$$
a(P)+\dim V^I-\dim(\ker N)^I+n(\psi)\dim V.
$$

`epsilon_shift_ratio` proves that the conditional epsilon value at $s+t$
divided by its value at $s$ is $q_F^{-t\,\mathrm{fullExponent}}$. The
ordinary spectral term follows from `ConductorExponent.spectralConductor`
for a continuous representation and the local-constant system in the
conventions. The quotient determinant contributes the spectral parameter
at $t$ raised to the dimension of the quotient. Its constant factor
cancels. The proof uses the equality of residue cardinalities for the
bottom field and combines complex powers with a positive real base.

`ReflectedPair.of_conductors` specializes to $t=1/2$. Equal full exponents
for the two presentations give equal epsilon ratios even at different
starting points. Together with the matrix criterion this proves both
required modulus comparisons. The matrix and conductor comparisons remain
hypotheses. The epsilon proof here concerns the base field only.
