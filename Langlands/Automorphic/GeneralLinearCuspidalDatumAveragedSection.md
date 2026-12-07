# Compact averages of translated sections of a cuspidal datum are sections

Fix a number field \(F\) with compact adele quotient, a block shape of
\(\mathrm{GL}_n\) with blocks of sizes \(d_j + 1\) (`cuspidalDatumShape d hd`)
and block parabolic \(P\), and cuspidal realizations \(S_j\) of the blocks,
trivial on the split centres. Let \(K\) be the standard maximal compact
subgroup of \(\mathrm{GL}_n(\mathbb A)\), \(K_\infty\) its archimedean part
with normalized Haar measure, and \(K_f\) the standard integral subgroup of the
finite adelic group. Write
\(c_a(g) = \mathrm{pr}\,H(ga) - \mathrm{pr}\,H(g)\)
(`cuspidalDatumHeightShift d hd a`) for the increment of the centre-projected
height vector.

## Statement

`heightProfileWeight d hd w χ0 a` is the weight
\(\omega(g,\kappa) = w(\kappa)\, \chi_0(c_a(g\kappa))\). With it,
`compactAveragedSection` gives
\[
  \Theta(g) = \int_{K_\infty} w(\kappa)\, \chi_0\bigl(c_a(g\kappa)\bigr)\,
  \varphi(g\kappa a)\, d\kappa .
\]
`CompactAveragedHeightSectionStatement F d hd S` has the following
hypotheses:

- the \(S_j\) are trivial on the split centres;
- \(\varphi\) is a section of the cuspidal datum (`IsCuspidalDatumSection`);
- \(w\) is a continuous weight on \(K_\infty\) whose left translates span a
  finite-dimensional space (`finiteWeights`);
- \(\chi_0 : \mathbb R^k \to \mathbb C\) is smooth;
- \(a\) is an adelic point.

It states that \(\Theta\) is again a section of the cuspidal datum.
`compactAveragedHeightSection` proves it.

## Auxiliary results

- `continuous_of_smooth_slices`: a function whose archimedean slices
  \(x \mapsto f((x,b))\) are smooth and which is right invariant under an open
  subgroup of the finite adelic group is continuous
  (`continuous_evaluateSmoothSlices`). In particular sections are continuous.
- `compactAveragedSection_slice_mem_smoothFunctions`: the archimedean slices of
  \(\Theta\) are smooth. Since \((x,b)\kappa = (x\kappa, b)\), the slice at
  \(b\) is the weighted compact average
  \(x \mapsto \int w(\kappa)\, f(x\kappa)\, d\kappa\)
  (`ArchimedeanGL.CompactWeightedAverage.average_mem_smoothFunctions`) of the
  product \(f\) of two smooth functions. One factor is
  \(x \mapsto \chi_0(c_a((x,b)))\), smooth by
  `heightShiftProfile_mem_smoothFunctions`. The other is the right translate by
  \(a_\infty\) of the slice of \(\varphi\) at \(b a_f\).
- `ofFinite_mul_eq_mul_ofFinite`: \(j a = a\,(a_f^{-1} j a_f)\) for a finite
  adelic point \(j\). `conjOpenSubgroup t L` is the open subgroup of points
  whose conjugates \(t^{-1} j t\) lie in \(L\) (`mem_conjOpenSubgroup`).
- `averagedStabilizer a J` is the open subgroup of \(j \in K_f\) with
  \(a_f^{-1} j a_f \in K_f \cap J\), where \(J\) is the stabilizer of
  \(\varphi\). `compactAveragedSection_mul_ofFinite` shows that \(\Theta\) is
  right invariant under it. Finite and archimedean points commute, \(H\) is
  right \(K\)-invariant (`cuspidalDatumHeight_mul_standardCompact`), and
  \(j\) moves past \(a\) as \(a_f^{-1} j a_f\).
- `averagedSectionLinear` is the average as a linear function of the weight
  \(w\). The integrands are continuous on the compact group \(K_\infty\)
  (`continuous_heightProfileIntegrand`).
- `compactAveragedSection_mul_ofInfinite`: for \(q \in K_\infty\),
  \(\Theta_w(gq) = \Theta_{\lambda(q)w}(g)\), where
  \(\lambda(q)w(\kappa) = w(q^{-1}\kappa)\) (`leftRegular`). This uses the left
  invariance of Haar measure (`integral_mul_left_eq_self`).
- `finiteDimensional_span_compactAveragedSection_translates`: the right
  translates of \(\Theta\) by \(K\) span a finite-dimensional space. Write
  \(q \in K\) as \(q_f q_\infty\). Cover \(K_f\), which is compact
  (`FiniteAdelicGL.isCompact_standardIntegral`), by finitely many cosets
  \(t\,J''\) of the open stabilizer \(J''\). Then
  \(g \mapsto \Theta(gq)\) equals \(g \mapsto \Theta_{\lambda(q_\infty)w}(g t)\)
  for some \(t\) in the finite set. It lies in the sum over \(t\) of the images
  of the finite-dimensional orbit span of \(w\) under
  \(w' \mapsto (g \mapsto \Theta_{w'}(g t))\).

## Proof of the main statement

The archimedean smoothness and the finite-level invariance are the results
above. Continuity follows from them, and right \(K\)-finiteness is
`finiteDimensional_span_compactAveragedSection_translates`. The weight
\(\omega(\cdot,\kappa)\) is left invariant under the block parabolic
(`cuspidalDatumHeightShift_parabolic_mul`) and integrable in \(\kappa\).
`compactAveragedSectionSlices` then gives the invariance under the unipotent
radical and the Levi slice condition.

The averages with \(\chi_0\) a translate of a compactly supported profile are
the sections used to approximate compact averages of translated
pseudo-Eisenstein packets by finite combinations of packets.
