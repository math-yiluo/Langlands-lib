# A pointwise bound for a single-truncation pairing

`Langlands.Global.ArthurTruncation.NormOneTruncationWeightedPairingBoundStatement` concerns
a connected reductive group \(G\) over a number field \(F\) with a maximal split torus, a
cocharacter \(\nu\) fixing the positive chamber, a compact subgroup \(K\) of
\(G(\mathbb A)\) in good position (Iwasawa), relative root reflection data, the
bijectivity of the real-linear restriction map
\(X_F(P_0) \otimes \mathbb R \to X_F(T) \otimes \mathbb R\) from the minimal parabolic
\(P_0\) to the torus (`restrictToTorus F i ν ∅`, the real scalar extension of restriction of
rational characters), an embedded Lie atlas of the archimedean
norm-one group with \(e\)-dimensional tangent space, and a closed embedding
\(\rho : G \to GL_N\) whose matrix height \(\|\cdot\|\) (`adelicSourceNorm`) measures
growth. Write \(\Lambda^T\) for Arthur's truncation on \(G(\mathbb A)^1\)
(`normOneTruncation`) at a truncation parameter \(T \in \mathfrak a_0\), and \(\Delta_0\)
for the simple relative roots.

## Statement

Assume that \(\nu\) is a generic cocharacter (`IsGenericCocharacter i ν`), that \(N > 0\)
and that \(\rho\) has closed image. Then there is a threshold \(c\) with the following
property. Let \(U \subseteq \mathfrak a_0\) be a set of truncation parameters on which each
\(|\alpha(T)|\), \(\alpha \in \Delta_0\), is bounded, and with \(\alpha(T) > c\) for every
\(T \in U\) and \(\alpha \in \Delta_0\). Let \(K_0\) be an open compact subgroup of
\(G(\mathbb A_f)\), \(p\) a real number and \(n\) a positive integer. Then there are a
finite set \(\mathcal D\) of norm-one differential operators (finite complex combinations
of words in the coordinate tangent basis of \(G(F_\infty)^1\)) and a constant
\(B \ge 0\) with this property. Let

- \(\varphi\) be a function on \(G(\mathbb A)^1\) that is left invariant under the rational
  norm-one points, right invariant under \(K_0\), and has smooth archimedean slices
  (`IsNormOneCr atlas ∞ K₀`);
- \(b : \mathcal D \to \mathbb R_{\ge 0}\) satisfy
  \(|D\varphi(x)| \le b(D)\,\|x\|^{p}\) for all \(D \in \mathcal D\) and
  \(x \in G(\mathbb A)^1\);
- \(\psi\) be a function on \(G(\mathbb A)^1\) that is left invariant under the rational
  norm-one points, with \(|\psi(x)| \le C\,\|x\|^{n}\) for a constant \(C \ge 0\).

Then for every \(T \in U\) and every \(x \in G(\mathbb A)^1\),
\[
  \bigl|\Lambda^T\varphi(x)\,\overline{\psi(x)}\bigr|
    \le C \Bigl(B \sum_{D \in \mathcal D} b(D)\Bigr).
\]
One threshold, one finite set \(\mathcal D\) and one constant \(B\) serve every parameter
\(T\) in \(U\) and every pair \(\varphi, \psi\). The theorem
`exists_normOneTruncation_weightedPairing_le` proves the statement.

## Provenance

The fixed-parameter form of the underlying estimate is Arthur's Proposition 13.2(b),
equations (13.5)–(13.6), in J. Arthur, *An introduction to the trace formula*, Clay Math.
Proc. 4 (2005), printed p. 71, proved on pp. 71–73 following Lemma 1.4 of J. Arthur,
*A trace formula for reductive groups II*, Compositio Math. 40 (1980), stated on printed
pp. 95–96 and proved on pp. 96–97. Given a Siegel set,
orders \(N, N_0\) and an open compact \(K_0\), Arthur bounds
\(\sup_{x \in S^1} \|x\|^{N} \int |\Lambda^T\varphi(\omega,x)|\,d\omega\) by a constant
times \(\sup_y \|y\|^{-N_0} \sum_i \int |X_i\varphi(\omega,y)|\,d\omega\) for a finite set
of left invariant differential operators \(X_i\). The Library form
`normOneFamilyEstimateOn` is uniform over a set of truncation parameters with bounded
absolute simple-root values beyond one threshold. The statement above is an internal
consequence of that uniform estimate for a single function.

## Proof

The threshold is the larger of the thresholds of `normOneFamilyEstimateOn` and of the
self-adjointness theorem `truncationSelfAdjoint`. Its first part is the input of
`normOneTruncation_locallyBounded`, which gives local boundedness and rational invariance of
\(\Lambda^T\varphi\). Fix a Siegel set covering
\(G(\mathbb A)^1\) modulo rational points (`iwasawaSiegelCovering`) and put
\(n_0 = 1 + \max(0, \lceil p \rceil)\), a positive integer with \(p - n_0 \le 0\) for every
real \(p\). The family estimate with output
order \(n\) and input order \(n_0\) gives \(\mathcal D\), a smoothness order and a constant.
Apply it to the one-point measure space carrying \(\varphi\). A positive lower bound
\(c_H\) for the height gives
\[
  \|y\|^{-n_0} \sum_{D \in \mathcal D} |D\varphi(y)|
    \le c_H^{\,p - n_0} \sum_{D \in \mathcal D} b(D),
\]
so \(\|y\|^{n} |\Lambda^T\varphi(y)| \le B \sum_D b(D)\) on the Siegel set, with \(B\) the
family constant times \(c_H^{\,p-n_0}\). Every norm-one point is a rational translate of a
norm-one point of the Siegel set. Both \(\Lambda^T\varphi\) and \(\psi\) are invariant under
that translation, and \(|\overline{\psi(y)}| \le C\|y\|^{n}\) cancels the factor
\(\|y\|^{n}\).
