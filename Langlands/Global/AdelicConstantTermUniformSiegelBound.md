# Uniform Siegel bounds for ordinary constant terms

`StandardParabolicFamily.constantTermUniformSiegelBound` fixes an algebraic Siegel setup,
a closed matrix embedding, a standard parabolic, and a weak chamber threshold.
Assume each selected function is left invariant under \(G(F)\). For one fixed
degree \(m\) and every compact set \(D\) of right factors, suppose there is a
common bound
\(\lvert f_x(a w)\rvert \le B_D \delta(a)^{1/2}\sigma(a w)^m\)
for the selected parameters \(x\), weak chamber points \(a\), and \(w\in D\).
Then the ordinary constant term satisfies the same estimate, with degree \(m\)
and a constant depending on the chosen compact set of right factors.

The radical probability average uses the restriction of rational invariance
to the radical's rational points. Apply the assumed bound to the enlarged
compact set \(D\) supplied by the constant-term averaging lemma. Comparing the
logarithmic height on that set to the height at the torus point yields a
majorant depending only on the torus point. After averaging, use the compact
height comparison with the inverses of the original right factors to recover
the height at the full argument. This transfers the form of the bound in
Delorme's Proposition 4.1 to the ordinary constant term used before Lemma 5.2.

Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, pp. 17–19.
