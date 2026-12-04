# Comparison of the weighted Levi continuation with the norm-one coefficient

The module `Langlands.Global.AdelicLeviPairingContinuationComparison` transfers a
continuation of the compact-averaged norm-one Levi sum to the weighted Levi integral of
`HasRegularizedLeviTruncatedInnerProduct`. The setting is that of
`Langlands.Global.AdelicNormOneLeviPairingWeight`: \(G\) is connected reductive over a
number field with a maximal split torus, \(\nu\) is generic, \(K\) is compact in good
position, and \(P\) is a set of simple roots with Levi \(M_P\). For \(R \subseteq P\),
`normOneLeviTwistedTerm` is the twisted Levi pairing kernel on
\(K \times \Gamma_R^1\backslash M_P(\mathbb A)^1\). This space carries the compact Haar
probability times the Haar quotient measure \(\mu_R\).

## Statements

`exists_negativeCorootParameters_normOneLeviTerm`. Let \(R \subseteq P\), \(T\) a
truncation parameter, \(\rho\) a closed matrix embedding and \(\varphi,\psi\) automorphic
for \(Q_P\). Assume the relative truncation along \(R\) satisfies the uniform decay
estimate `hD` on positive torus translates of compact sets. Then there is \(B \ge 0\)
such that for every \(\omega\) in `negativeCorootParameters ν D B` the norm-one term is
integrable for the product measure.

`exists_hasRegularizedLeviPairing_of_normOneContinuation`. Fix a Haar measure
\(\mu_M\) on \(M_P(\mathbb A)\), a real-linear isomorphism
\(e : \mathbb R^n \cong X_F(P_P)\otimes\mathbb R\), and an integrable measurable
\(\beta\). There is \(a > 0\) with the following property. Let \(\varphi,\psi\) be
continuous and left invariant under \(U_P(\mathbb A)M_P(F)\), with central exponents
\(x, x'\) on the canonical split centre of \(M_P\) satisfying \(x + \overline{x'} = 0\).
Let \(C\) be meromorphic in coordinates on a set \(U\) containing \(0\). Let \(W\) be a
nonempty set that is open in every complex coordinate system. Assume that for every
\(\omega \in W\) all norm-one terms \(R \subseteq P\) are integrable and that
\(C(\omega)\) equals the sum of their integrals. Then the weighted Levi pairing has
regularized value \(a \bigl(\int \beta\bigr) C(0)\) at \(\omega = 0\), in the sense of
`HasRegularizedLeviTruncatedInnerProduct`.

## Proof

For the first statement, `exists_lintegral_leviPairingKernel_le` bounds the norm
integral of the kernel over the norm-one fundamental domain uniformly for \(g \in K\).
The kernel is measurable and invariant under \(\Gamma_R^1\), so it descends measurably
to the quotient (`LeftCosetSpace.measurable_out_of_invariant_prod`). The quotient
integral equals the fundamental-domain integral
(`LeftCosetSpace.lintegral_discreteQuotientMeasure`), and Tonelli gives a finite
integral against the compact probability.

For the second statement, the auxiliary lemma `weightedTermComparison` applies
`exists_leviWeightedTerm_eq_normOne`. For balanced exponents the factor
\(a^{-(x+\overline{x'})}\) in `leviTwistedPairingIntegrand` equals \(1\). Each weighted
term is then integrable and equals \(a \bigl(\int\beta\bigr)\) times its norm-one term,
with \(a\) independent of \(R\), \(T\), \(\omega\) and the forms. The function
\(\omega \mapsto a \bigl(\int\beta\bigr) C(\omega)\) is meromorphic on \(U\). On \(W\) it
agrees with the absolutely convergent weighted sum `leviTwistedTruncatedInnerProduct`,
which is the definition of the regularized value.

## Provenance

The comparison is the decomposition of Lapid's regularized Levi integral along the
split centre: [E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, §§5.1–5.2 and 7](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329).
