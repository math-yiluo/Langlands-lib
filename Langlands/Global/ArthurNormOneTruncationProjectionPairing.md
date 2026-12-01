# The projection pairing for Arthur truncation on the norm-one quotient

`ArthurTruncation.exists_truncation_projectionPairing` is the identity
\((\Lambda^T\phi,\Lambda^T\psi)=(\Lambda^T\phi,\psi)\) on the norm-one rational quotient
\(G(F)\backslash G(\mathbb A)^1\) of a connected reductive group \(G\) over a number field. It is
stated for the canonical quotient Haar measure `normOneRationalQuotientHaarMeasure F G`, the
minimal standard parabolic of a maximal split torus and a generic cocharacter, and a compact
Iwasawa subgroup \(K\). There is a threshold \(c\) such that, for every cutoff parameter \(T\)
with \(\alpha(T)>c\) for all simple relative roots \(\alpha\), the following holds:

* the first function is the evaluation \(\phi\) of a smooth rational function `f`. When the
  matrix size \(N\) of the closed embedding `rho` is positive, `f` has uniform moderate growth;
* the second function \(\psi\) is measurable, bounded on compact sets, left
  \(G(F)\)-invariant, and of moderate growth.

Then \(q\mapsto\Lambda^T\phi(q)\,\overline{\Lambda^T\psi(q)}\) and
\(q\mapsto\Lambda^T\phi(q)\,\overline{\psi(q)}\) are integrable on the quotient, evaluated at the
chosen representatives \(q\mapsto q.\mathrm{out}\), and their integrals agree.

## Proof

The threshold is the largest of the thresholds of three Library results:
`iwasawaTruncationRapidDecay` (rapid decay of \(\Lambda^T\phi\) on Siegel sets),
`iwasawaTruncationIdempotent` (vanishing of the cuspidal-chamber constant terms of
\(\Lambda^T\phi\), and idempotence), and `truncationSelfAdjoint` (left invariance of
\(\Lambda^T\phi\) and self-adjointness).

*Rapid decay on representatives.* For the full set of simple roots, `iwasawaSiegelCovering`
gives \(G(\mathbb A)=G(F)\,S^G(T_1,\omega)\). So each adelic point is a \(G(F)\)-translate of a
point of the Siegel set \(S^G(T_1,\omega)\). Rational points have norm one by the product formula.
Hence, if the original point has norm one, its Siegel representative also lies in
\(G(\mathbb A)^1\). Every point of the norm-one quotient therefore has a representative in
\(S^G(T_1,\omega)\cap G(\mathbb A)^1\), which is the set on which the rapid-decay hypothesis
bounds \(\Lambda^T\phi\). Rapid decay against the source norm gives the following, because the
matrix height is a fixed scalar multiple of the source norm and is at least one. For every
\(r\ge 0\) there is a uniform bound for \(|\Lambda^T\phi(x)|\,\|x\|^r\) on these
representatives.

*The second integral.* \(\psi\) is bounded by a constant times a power \(\|x\|^r\) of the matrix
height. The product \(\Lambda^T\phi\cdot\overline\psi\) is \(G(F)\)-invariant, so its value at
the chosen representative equals its value at the Siegel representative, where the previous
bound applies. The norm-one quotient has finite volume, so the bounded measurable function is
integrable.

*Expansion of \(\Lambda^T\psi\).* By definition \(\Lambda^T\psi\) is the signed sum over subsets
\(S\) of the simple roots of \(\sum_{\delta\in P_S(F)\backslash G(F)}\) of the cutoff kernel. For
\(S\) equal to all simple roots, `tsum_cutoffKernel_full_eq` shows that the inner sum is
\(\psi\). Its term in the product with \(\Lambda^T\phi\) is therefore the second integrand. For a
proper \(S\) choose a simple root \(\alpha\notin S\). Where the chamber cutoff of \(S\) is nonzero,
the weight of \(\alpha\) at \(H(x)-T\) is positive. The constant term of \(\Lambda^T\phi\) along
\(P_S\) then vanishes there by `iwasawaTruncationIdempotent`. So
`integrable_cutoffSummand_and_integral_eq_zero` shows that the term of \(S\) is integrable with
integral zero. Summing the finitely many terms gives integrability of the first integrand and
the equality of integrals.

*Matrix size zero.* When \(N=0\) the closed embedding forces \(G(\mathbb A)\) to be trivial
(`subsingleton_adelicGroupPoints_of_closed_zeroMatrix`). Then \(\Lambda^T\phi\) is supported on
a point, so self-adjointness applies with \(\Lambda^T\phi\) as test function. Both integrals over
the one-point quotient are the total mass times the value at the identity, and the total mass is
nonzero. With idempotence \(\Lambda^T\Lambda^T\phi=\Lambda^T\phi\) this gives the pointwise
identity \(\Lambda^T\phi\,\overline{\Lambda^T\psi}=\Lambda^T\phi\,\overline\psi\). Both integrands
are constant on the finite-measure quotient.

## Sources

This is the argument of J. Arthur, *A trace formula for reductive groups II: applications of a
truncation operator*, Compositio Math. 40 (1980), Lemma 1.3 and the remark after its proof,
pp. 91–92 (PDF pp. 6–7), registered as `arthur-1980-trace-formula-reductive-groups-II`. The
same argument appears in J. Arthur, *An introduction to the trace formula* (2005), Proposition 13.1 and p. 69
(volume PDF pp. 80–81), registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`.
The domination of the coset sums is the estimate of J. Arthur, *A trace formula for reductive
groups I*, Duke Math. J. 45 (1978), Corollary 5.2, pp. 936–937 (PDF pp. 26–27), registered as
`arthur-1978-trace-formula-reductive-groups-I`. Here it takes the form of
`exists_chamberCutoff_cosetMajorant`. Arthur 1978, §6, p. 941 (PDF p. 31), recalls the Siegel
covering \(G(\mathbb A)=P_1(F)\,S^{P_1}(T_0,\omega)\) for every standard parabolic \(P_1\), over
\(\mathbb Q\). The Library's `iwasawaSiegelCovering` is its number-field form, and the proof uses
only the case \(P_1=G\). The Lean proof integrates on the norm-one quotient with
quotient representatives, as described above. It does not use the \(L^2\) inner product.
