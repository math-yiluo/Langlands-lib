# Inverting the logarithmic coefficients on the Levi interval

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, pp. 567–568, equations (3)–(5) and the following
regrouping, give the algebraic step in the existence proof for invariant
approximation. `GermInversionStatement` isolates that step, including the
passage through weak equivalence from V.6.1, pp. 564–565.

Fix the root set `R` and the Levi split space \(a=\mathfrak a_M\).
`leviSpaces R a` indexes the Levis containing \(M\) by their split spaces,
so \(K\le L\) here means that the group indexed by \(K\) contains the one
indexed by \(L\). Write \(a_L=\dim L\). The entries \(r_{LK}\) are
logarithmic functions on the regular set in \(a\), with \(r_{LL}=1\).
The intended entries are \(r^{\tilde K}_{\tilde L}(\gamma,\exp(H_L),B)\),
already pulled back along the projections. Equation (3) lets the same
entries serve all rational representatives of each induced orbit.

`inverseRow` implements (4) by recursion on codimension. It starts at
\(b_a=1\) and for \(K\ne a\) sets
\[
 b_K=-\sum_{K<L} b_L r_{LK}.
\]
The statement asserts \(\sum_{K\le L} b_L r_{LK}=\mathbf 1_{K=a}\)
as an equality of logarithmic functions. `inverseMultiplier` includes the
sign \((-1)^{a_M-a_L}\) of (5). For a single induced distribution \(d\),
`inverseLift` tensors this signed function with \(d\). Its image under
`toTensorGerm` is the corresponding germ tensor. The statement specifies
the value of the lift at each regular point.

For every representative \(i\in s_L\), suppose a scalar function
\(F_{Li}\) is weakly equivalent to `signedExpansion`, namely
\[
 \sum_{K\le L}(-1)^{a_L-a_K} r_{LK}(H) v_{LiK}.
\]
Suppose also that the sum of the values \(v_{LiK}\) over \(i\) is
\(c_K\), independent of the intermediate Levi \(L\). In the application
these are the values on a fixed test after further induction, with the
measures included. The conclusion is exactly the cancellation used on
p. 568, expressed as weak equivalence
\[
 \sum_L (-1)^{a_M-a_L} b_L(H) \sum_{i\in s_L} F_{Li}(H)
 \ \sim\ c_a.
\]
This statement concerns scalar expansions and the tensor of an individual
generator. Constructing the orbital coefficients, proving the analytic
expansions, and extending the approximation to distributions are separate
parts of the argument.
