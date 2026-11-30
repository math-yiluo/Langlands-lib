# Coefficients of a tensor in the fixed compact product chart

This module evaluates the probability-normalized coefficient map of an unramified twist on a
vector written in the fixed compact product chart. Its formula is the compact form of the
coefficient map \(v\otimes\ell\mapsto(g\mapsto\ell(gv))\) on the tensor of an induced
representation with the induction of the smooth dual.

## Data and hypotheses

The data are those of `NormalizedProductCompactTensor`. \(G\) is a locally compact, second
countable, Hausdorff nonarchimedean group with its Borel structure, and
`h : IsSemidirectDecomposition P M U` has closed \(P\) and \(U\) and a continuous Levi projection.
\(P\) carries an explicit `LocallyCompactSpace P` instance. `K : OpenSubgroup G` has compact
underlying set (`hK`) and \(G=PK\) in the form `hPK : ∀ g, ∃ p : P, ∃ k : K, g = p * k`. The
positive characters `ν i` of \(M\) are continuous. `A` is a smooth complex representation of
\(M\), and for an unramified parameter \(z\) we write \(B(z)\) for its twist by \(z\). The
coefficient map also requires unimodularity `hG`, the modulus comparison `hδ` on \(P\), and
admissibility `hA` of \(B(z)\), exactly as for `CompactInduction.coefficientMap`.

`compactFactorization_mem` restates `hPK` in the membership form
\(\forall g,\ \exists q\in P,\ \exists k\in K,\ g=qk\) taken by `CompactInduction.coefficientMap`.

## The formula

Let \(a\) be a vector of the compact picture `CompactInductionPicture h K A` and \(b\) one of
`CompactInductionPicture h K A.contragredient`. Write
\(\kappa_z\) for `unramifiedNormalizedInductionCompactEquiv` at \(z\) (restriction of the
normalized induction of \(B(z)\) to \(K\)), \(\kappa^\vee_z\) for `normalizedDualCompactEquiv` at
\(z\) (the induction of the smooth dual of \(B(z)\), compared with the inverse twist of the dual of
\(A\), restricted to \(K\)), and \(\kappa_{2,z}\) for `productInducedCompactEquiv` at \(z\).
`CompactProductChartCoefficientStatement` states, and `coefficientMap_compactProductChart`
proves, that for any two parameters \(z,w\), every admissibility witness `hA` of \(B(z)\) and
every \(x\in G\),

\[
 \operatorname{coefficientMap}_{B(z)}\bigl(\kappa_{2,z}^{-1}(\operatorname{chart}_w(a\otimes b))\bigr)(x)
   =\int_K \bigl\langle(\kappa^\vee_z)^{-1}(b)(k),\ \kappa_z^{-1}(a)(kx)\bigr\rangle\,d\kappa(k),
\]

where \(\operatorname{chart}_w\) is `normalizedCompactProductChart` at \(w\), the pairing is
`smoothDualPairing` of \(B(z)\) between its smooth dual and itself, the integrand evaluates
the induced functions by `Induction.eval`, and \(\kappa\) is the Haar probability
`CompactInduction.measure K hK`.

## Proof

`normalizedCompactProductChart_eq` replaces the chart at \(w\) by the chart at \(z\). By its
definition the chart at \(z\) sends \(a\otimes b\) to
\(\kappa_{2,z}\bigl(T(\kappa_z^{-1}(a)\otimes(\kappa^\vee_z)^{-1}(b))\bigr)\), with
\(T\) = `normalizedProductInductionTensorEquiv` for \(B(z)\) and its smooth dual; this
step is definitional. Cancelling \(\kappa_{2,z}^{-1}\circ\kappa_{2,z}\) by
`Representation.Equiv.symm_apply_apply` leaves the coefficient of a pure tensor, which is
`CompactInduction.coefficientMap_tmul`. The quotient compactness instance needed to state
\(T\) is derived from `hPK` by `compactSpace_leftQuotient_of_compact_representatives`.

The proof uses explicit equalities joined by `congrArg` and `Eq.trans` rather than rewriting,
because the elaborated target types the closedness of the product radical by two definitionally
equal but syntactically different sets.

## Source

The coefficient map on \(I_{P\times P}^{G\times G}(E\otimes E^\vee)\) is Waldspurger, *La formule
de Plancherel pour les groupes p-adiques, d’après Harish-Chandra*, J. Inst. Math. Jussieu 2
(2003), V.1, printed p. 288, with the compact realizations of IV.1, printed pp. 276–277
(registered as `waldspurger-2003-plancherel`). The probability normalization of the integral
over \(K\) is the one fixed in `CompactNormalizedInductionDuality`. The parameter-independent
chart and this evaluation formula are the Library's own formulation, combining the cited
comparisons.
