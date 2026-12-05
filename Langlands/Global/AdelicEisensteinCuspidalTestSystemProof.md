# Proof of the cuspidal equations of the characterizing system of Eisenstein series

Module `Langlands.Global.AdelicEisensteinCuspidalTestSystemProof`. The theorem
`Langlands.Global.eisensteinCuspidalTestSystem` proves
`Langlands.Global.EisensteinCuspidalTestSystemStatement.{u}` (module
`AdelicEisensteinCuspidalTestSystemStatement`) at an arbitrary universe `u`, with no hypothesis.
[Exact statement](AdelicEisensteinCuspidalTestSystemStatement.md)

The statement is the part of Bernstein–Lapid, Proposition 8.4, that concerns the cuspidal
equations (8.2b): in the setting of `EisensteinSystemDominationStatement` there are a threshold
\(R_0\), a standard parabolic family, a maximal compact Iwasawa subgroup \(K'\) and, for every
linear coordinate system \(e:\mathbb C^n\simeq X^*(P)\otimes\mathbb C\), translation polynomials
\(D_{J,b,Q}(s)\), monic of a degree independent of \(s\), with nonzero constant coefficient and
entire coefficients, such that on every space \(\mathfrak F^R_L\) there is an analytic system of
scalar linear equations whose solutions satisfy (8.3) (the polynomial in the left translation by
\(b\) sends \(C_Qv\) into the cuspidal annihilator along \(Q\)), which has every vector with
underlying function \(E(\varphi,e(s))\) as a solution at \(R_0\)-regular \(e(s)\), and whose
automorphic solutions at \(R_0\)-regular \(e(s)\) have underlying function \(E(\varphi,e(s))\).

## Proof

The theorem is the single term

```lean
eisensteinCuspidalTestSystem_of eisensteinStandardization eisensteinUniformCuspidalExpansion
  eisensteinRegularUniqueness cuspidalProjectionDecomposition leviCuspFormPairingMajorant
  parameterTwistAutomorphy
```

`eisensteinCuspidalTestSystem_of` (module `AdelicEisensteinCuspidalTestSystemReduction`) proves
`EisensteinCuspidalTestSystemReductionStatement`, the implication from six propositions to the
statement. The term applies it to proofs of the six premises, all at the same universe:

1. `EisensteinStandardizationStatement`, proved by `eisensteinStandardization` (module
   `AdelicEisensteinStandardizationProof`): passage to a standard family with a compact in good
   position, after an archimedean right translation (Bernstein–Lapid §2.1–2.2).
2. `EisensteinUniformCuspidalExpansionStatement`, proved by
   `eisensteinUniformCuspidalExpansion` (module `AdelicEisensteinUniformCuspidalExpansionProof`):
   Corollary 6.10 for finite families, with uniform competing labels and degree bound.
3. `EisensteinRegularUniquenessStatement`, proved by `eisensteinRegularUniqueness` (module
   `AdelicEisensteinRegularUniquenessProof`): the uniqueness (6.22) for finite families under the
   competing-exponent support of (6.21).
4. `CuspidalProjectionDecompositionStatement`, proved by `cuspidalProjectionDecomposition`
   (module `AdelicCuspidalProjectionDecompositionProof`): unique cuspidal projections of
   constant terms of automorphic forms, with finite exponent decompositions.
5. `LeviCuspFormPairingMajorantStatement`, proved by `leviCuspFormPairingMajorant` (module
   `AdelicLeviCuspFormMajorantProof`): integrable majorants of the Levi cusp forms against every
   growth weight (Mœglin–Waldspurger I.2.18), which make the cusp tests continuous on
   \(\mathfrak F^R_L\).
6. `ParameterTwistAutomorphyStatement`, proved by `parameterTwistAutomorphy` (module
   `AdelicParameterTwistAutomorphy`): automorphy of the twist \(\varphi_\lambda\) (§2.2).

The construction of the system and the verification of its four properties are in the Markdown
of the reduction. [Reduction](AdelicEisensteinCuspidalTestSystemReduction.md) In outline:
premise 1 replaces \(P\), \(K\) and \(\varphi\) by a standard parabolic \(P_I\) of a standard
family, a compact \(K'\) in good position and finitely many automorphic forms \(\varphi'_i\),
with exponential coefficients in the parameter \(\lambda'\). The polynomials are products of
powers of linear factors \(X-b^{\nu}\), whose roots are the values at the translation point \(b\)
of unnormalized labels \(\nu\) (`parameterPower`). At a point \(b\) of the positive split component
of \(Q\), the competing roots are the values \(b^{\nu}\) of the competing unnormalized labels
\(\nu\) of premise 2. For \(Q\le I\), the polynomial of the homogeneous equations also has the roots
\(b^{\mu+\lambda'|_{P_Q}}\), where \(\mu\) runs over the exponents of the cuspidal projections of
premise 4 and \(\lambda'|_{P_Q}\) is the restricted parameter. A translation point \(b\) given in
the positive split component of \(J\), with \(Q\le J\), is first lifted to the positive split
component of \(Q\) (`splitComponentLift`). The equations are the cusp tests, continuous by premise 5,
of the common-point forms of (8.3) and (8.2b). Premise 2 shows that the regular Eisenstein
series is a solution. For an automorphic solution, premises 4 and 6 give the competing-exponent
support of (6.21), and premise 3 identifies the solution with the Eisenstein series.

## Sources

The statement and its sources are described in the Markdown of
`AdelicEisensteinCuspidalTestSystemStatement`: J. Bernstein and E. Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), 187–234 (literature id
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`), §6, Corollary 6.10 with (6.21) and
(6.22), p. 209, and §8.4, (8.2b), (8.3) and the proof of Proposition 8.4, pp. 223–224. The
implemented proof follows that argument through the reduction, with the differences listed in
its Markdown: one translation point per polynomial, unnormalized labels, and the homogeneous
equations (8.3) adjoined to the system.
