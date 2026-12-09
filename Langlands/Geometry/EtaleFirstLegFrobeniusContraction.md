# Contraction for a Frobenius twist with étale first leg

The declarations are in `AlgebraicGeometry.ProEtale.CondensedRing`.
For a package correspondence \(c\) with support \(C\),
`Correspondence.supportOpen` and `Correspondence.supportOpenInclusion`
give an open subscheme \(W\) of \(C\) and its inclusion \(j\) over \(k\).
`Correspondence.restrictSupport` has legs \(c_1\circ j\) and \(c_2\circ j\).
It transports \(j^*u\), for \(u:c_2^*\mathcal K\to c_1^!\mathcal K\),
using pullback composition, \(j^*\simeq j^!\) for an open immersion,
and exceptional pullback composition. This is the restriction on the
support in Varshavsky §1.1.9. Varshavsky writes the ordinary leg first,
so his \(c_2\) is the package's étale leg \(c_1\).
[Varshavsky, *Lefschetz–Verdier trace formula and a generalization of a theorem of Fujiwara*, §§1.1.8–1.1.9](https://arxiv.org/abs/math/0505564v2)

`EtaleFirstLegFrobeniusContractingStatement` takes an algebraic closure \(k\)
of a finite field \(k_0\), a separated finite-type scheme \(X\) over \(k\),
and a \(k_0\)-model with model Frobenius \(\Phi\). The coefficient object
\(\mathcal K\) is any bounded constructible complex with the package's
\(\overline{\mathbf Q}_\ell\) coefficients for
\(\ell\ne\operatorname{char}(k)\). The hypotheses on \(c\) are that
\(c_1\) is étale and \(c_2=\Phi^m\circ d\) for \(m\geq 1\).
`Correspondence.FixedRationalPoints` consists of rational points \(y\)
of the support where the legs agree. The proposition asserts that this
type is finite. At each such point it gives a support open containing
\(y\) on which the restricted correspondence satisfies
`Correspondence.IsContractingAt`. For every choice of fixed locus of
either correspondence, the lifted point is an open immersion. These
rational point immersions are also closed, so they exhibit reduced
open and closed pieces. The local terms of the two trace classes on
these point pieces are equal.

The local geometric input is the ideal estimate in Varshavsky
Definition 2.1.1 and Lemma 2.2.3. Put \(x=c_1(y)=c_2(y)\) and
\(q=|k_0|\). The model Frobenius is the absolute power map with the
coefficient Frobenius undone. Its \(m\)-th iterate pulls the maximal
ideal at \(x\) into the \(q^m\)-th power of the maximal ideal at
\(d(y)\). Pulling back by \(d\) gives
\(c_2^\#\mathfrak m_x\subseteq\mathfrak m_y^{q^m}\), where the left
side denotes the generated ideal. Since \(c_1\) is étale, its fibre
over \(x\) is a finite set of reduced \(k\)-points and
\(c_1^\#\mathfrak m_x=\mathfrak m_y\) at \(y\). Removing the other
points of this fibre yields the reduced point fibre required by
`IsContractingAt`. Its power inequality holds with exponent \(1\)
since \(q^m\geq 2\). This is the ramification-degree-one case of the
contraction estimate behind Corollary 2.2.4(b). The pointwise estimate
uses the finite-field model of \(X\) and applies to any \(d\) over \(k\).
[Varshavsky, Definition 2.1.1, §2.2.1, Lemma 2.2.3 and Corollary 2.2.4(b)](https://arxiv.org/abs/math/0505564v2)

The differences of the two leg pullbacks of elements of
\(\mathfrak m_x\) generate \(\mathfrak m_y\) modulo
\(\mathfrak m_y^2\). Nakayama's lemma makes the fixed local ring \(k\).
Thus each closed point of the finite-type fixed locus, all of which
are rational over \(k\), is a reduced open and closed point. These
points cover the fixed locus, and quasi-compactness gives finiteness.
The Frobenius graph case of this multiplicity-one phenomenon is the
stalk description in SGA \(4\frac12\), Rapport, Remarque 3.6, p. 88.
[Deligne, *Cohomologie étale*](https://link.springer.com/book/10.1007/BFb0091516)

The fixed locus of \(c|_W\) is the pullback of the fixed locus of \(c\)
along \(j\). On that open the trace class restricts to the trace class
of \(c|_W\). The local term at the chosen point is the restriction of
this class to the point followed by integration, so both calculations
give the same scalar. This is the open locality used in the proof of
Varshavsky Theorem 2.1.3, with the local term of §1.2.2(b).
[Varshavsky, §1.2.2(b) and Theorem 2.1.3](https://arxiv.org/abs/math/0505564v2)

## Use in the Lefschetz formula

For the contracting support restriction,
`Correspondence.restrict_traceClass_eq_pushforward_of_isContractingAt`
identifies the trace class on the point piece with the trace class of
the point endomorphism `Correspondence.contractingStalkMap`, pushed
forward to that piece. Integration and
`Correspondence.integral_traceClass_ofEnd` identify the local term with
the trace of this endomorphism. The local-term equality above transfers
that trace back to the original correspondence.

For proper \(X\) and proper ordinary leg, the reduced point pieces give
the finite disjoint cover in
`Correspondence.trace_globalOperator_eq_sum_localTerm`. This identifies
the categorical global trace with the sum of the stalk traces. In
`Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz.FrobeniusCorrespondenceLefschetzStatement`,
the comparison with the reduction system identifies the global
trace with the scalar extension of the alternating cohomological trace
and each stalk trace with the scalar extension of its `lambdaTrace`.
Injectivity of the coefficient field embedding gives the trace equality
over the original coefficient field.
[Varshavsky, Corollary 1.2.6 and Theorem 2.1.3](https://arxiv.org/abs/math/0505564v2)
