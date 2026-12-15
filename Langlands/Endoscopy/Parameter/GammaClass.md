# Modified gamma and order on GL parameter classes

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.5 and 1.7, use local factors on representations taken up to equivalence. `classGamma` and `classOrder` realize this convention for the nonarchimedean GL model. The first is the normalized modified gamma function for a fixed additive character and Haar measure. The second is the order of the Artin L-factor at one.

An intertwiner of the full Langlands group induces `wdPairEquiv` for the geometric norm. In particular it intertwines the derivatives giving monodromy. Passing to duals reverses the arrows, so the inverse of the dual equivalence gives `artinFactorEquiv` in the original direction. The inertia-fixed monodromy kernels give equal Euler polynomials by `WeilDeligne.eulerPolynomial_eq_of_equiv`. Substitution into the spectral expression gives equal L-functions and hence equal orders. The full corrected epsilon values agree by `conditionalEpsilonValue_eq_of_equiv`. Combining these equalities gives pointwise equality of the chosen modified gamma functions and allows quotient descent.

This descent uses equivalence of the full parameters. In Lemma 1.7.3 the hypothesis on the intertwiner only involves the infinitesimal parameters, and the comparison there concerns a quotient continued to zero.
