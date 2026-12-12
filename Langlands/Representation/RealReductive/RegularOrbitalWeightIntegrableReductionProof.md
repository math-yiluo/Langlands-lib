# Integrability of the orbital weight from temperedness

`regularOrbitalWeightIntegrableReduction` proves
`RegularOrbitalWeightIntegrableReductionStatement R` with both universe
parameters free. Given the tempered bound at a regular element \(\gamma\),
the proof chooses \(r=\sum_i \max(0,s_i)\) from the exponents in that bound.
This choice works for all the quotient measures in the statement.

Write \(w_r=\Xi(1+\sigma)^{-r}\) on \(^{0}G\). For \(y,z\) in a fixed
identity neighborhood, \(w_r(y^{-1}gz)\) is bounded above and below by
fixed positive multiples of \(w_r(g)\), uniformly in \(g\).
`SphericalXiLogComparison` bounds the two changes in \(\log\Xi\).
`CartanLengthProduct` gives the comparisons for \(1+\sigma\) by applying
the product bound in both directions. The neighborhood is chosen with
\(\sigma(y)\) and \(\sigma(y^{-1})\) bounded by \(1\), and with the Iwasawa
log modulus bounded by \(1\).

The proof restricts a nonnegative smooth ambient bump \(\varphi\) to \(^{0}G\).
Its restricted support is compact and contained in that neighborhood, and its
Haar integral is positive because the bump is \(1\) at the identity. For a
compact exhaustion \(K_n\), choose continuous compactly supported cutoffs
\(0\le \chi_n\le 1\) with \(\chi_n=1\) on \(K_n\). The test functions \(F_n\)
are the convolutions of \(w_r\chi_n\) with \(\varphi\) on both sides, using
`twoSidedKernelSmoothing`. They are nonnegative, smooth and compactly
supported. The mixed invariant derivatives are convolutions with derivatives
of the two outer kernels. The differentiated kernels have compact support
in the original support. Their \(L^1\) norms and the upper comparison for
\(w_r\) give \(|D F_n(g)|\le C_D w_r(g)\) for each mixed derivative,
uniformly in \(n\). Continuity and compact support of all the derivatives
give membership in `schwartzSpace`. For each \(s_i\le r\), multiplication
by \(\Xi^{-1}(1+\sigma)^{s_i}\) gives a uniform bound for the corresponding
Schwartz seminorm.

For each fixed \(g\), the points \(y^{-1}gz\) with \(y,z\) in the restricted
kernel support form a compact set. Eventually the cutoff equals \(1\) on
this set. The lower comparison and the positive Haar integral of the
kernel then give \(c w_r(g)\le F_n(g)\) for all sufficiently large \(n\),
where \(c>0\) is independent of \(g\). On the centralizer quotient, the
tempered estimate bounds the integrals of the continuous orbit functions
of \(F_n\) by a single finite constant. Fatou's lemma bounds the lower
integral of \(c w_r\) along the orbit by that constant. The orbit function
of \(w_r\) is continuous and therefore almost everywhere strongly
measurable, so finiteness of its lower integral yields Bochner integrability.

The approximation argument is derived from Harish-Chandra, *Discrete
Series for Semisimple Lie Groups II* (1966), §16, Theorem 4, pp. 30–31,
especially the use of convolution on p. 31. The Lean proof uses weighted
suprema for the seminorm bound, local comparison for the convolution
estimates and Fatou's lemma for the limit.
