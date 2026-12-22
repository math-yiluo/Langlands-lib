# How compact tests determine a distribution-valued germ

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.1–2, printed pp. 564–566, use scalar weak equivalence
to recover the top term in the approximation formula. `GermDeterminationStatement`
formalizes the last step of the uniqueness proof on p. 566 and the
identification of coefficient spaces in remark (2) on that page.

## Testing the top term

Write \(U\) for `regular R a`, \(P\) for `logFunctions R a` and
\(V=P/P_0\) for `GermSpace R a`. Let \(\pi:F\to X\) be a surjective
complex linear map, and \(D\) a subspace of the continuous complex dual
of \(X\). For lifts \(z,z'\in P\otimes_{\mathbb C}D\), their images in
\(V\otimes_{\mathbb C}D\) agree exactly when, for every \(f\in F\),
\[
 H\longmapsto z(H)(\pi f)-z'(H)(\pi f)
 \quad\text{is weakly equivalent to zero.}
\]
Here `evalLift` evaluates the logarithmic factor at \(H\in U\).
The convention for weak equivalence is that of `LogGerms`, with one
positive exponent for all adequate domains. The exponent may depend on
the test.

In V.6.2, \(F\) consists of compact tests, \(X\) is the invariant
quotient and \(D\) is the image of the induced orbital distributions
over the chosen finite union of classes. Haar coordinates are fixed on
both sides of the pairing. The assertion works for every such subspace
because the proof uses only that tests distinguish its elements. Once
the proper Levi terms have been accounted for, the displayed criterion
determines \(\xi^{\tilde G}(\gamma,B)\) for each \(\gamma\).

## Equal Levi and ambient group

For \(M=G\), the roots restrict to zero on \(\mathcal A_G\).
Under this condition the projected set of nonzero forms is empty.
For every complex vector space \(D\) the second assertion identifies
\(V\otimes_{\mathbb C} D\) with \(D\) by evaluating any lift at any
point of \(U\). Its inverse sends \(d\) to the class of \(1\otimes d\).
This implements the constant coefficient convention \(V_M^M=\mathbb C\)
used for the identity map in remark (2). The result concerns the
determination of the germ and the constant case. It does not establish
the existence of the general approximation or the estimates for lower
Levi terms.
