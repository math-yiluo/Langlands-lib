# Levi slices of compact averages of sections of a cuspidal datum

Fix a number field \(F\) with compact adele quotient, a block shape of
\(\mathrm{GL}_n\) with blocks of sizes \(d_j + 1\) (`cuspidalDatumShape d hd`),
with block parabolic \(P = MN\), and cuspidal realizations \(S_j\) of the
blocks. Let \(K\) be the standard maximal compact subgroup of
\(\mathrm{GL}_n(\mathbb A)\), \(K_\infty\) its archimedean part with normalized
Haar measure, and \(\delta_P^{1/2}\) the positive half modulus
(`leviHalfCharacter`, `parabolicHalfCharacter`). For a function \(f\) on
\(\mathrm{GL}_n(\mathbb A)\) and \(q \in K\), the normalized Levi slice
`normalizedSlice f q` is \(m \mapsto \delta_P^{-1/2}(m)\, f(mq)\) on
\(M(\mathbb A)\).

## Definitions

`compactAveragedSection ω φ a` is the average
\[
  \Theta(g) = \int_{K_\infty} \omega(g,\kappa)\, \varphi(g\kappa a)\, d\kappa
\]
of a function \(\varphi\) on \(\mathrm{GL}_n(\mathbb A)\), for a weight
\(\omega\) on \(\mathrm{GL}_n(\mathbb A) \times K_\infty\) and an adelic point
\(a\).

## Main statement

`CompactAveragedSectionSlicesStatement F d hd S` makes the following
assumptions:

- each \(S_j\) is trivial on the split centre;
- \(\varphi\) is a continuous section of the cuspidal datum
  (`IsCuspidalDatumSection d hd S φ`);
- \(\kappa \mapsto \omega(g,\kappa)\) is integrable for every \(g\);
- \(\omega(pg,\kappa) = \omega(g,\kappa)\) for every \(p\) in the adelic block
  parabolic;
- \(\Theta\) is continuous and the right translates \(g \mapsto \Theta(gq)\),
  \(q \in K\), span a finite-dimensional space.

Under these assumptions, \(\Theta\) is left invariant under the adelic
unipotent radical, and every normalized slice `normalizedSlice Θ q`,
\(q \in K\), lies in `blockCoefficientSpan S`. This is the span of the
functions \(m \mapsto \prod_j v_j(m_j)\) with \(v_j \in S_j\), the space
prescribed for slices by `IsCuspidalDatumSection`.
`compactAveragedSectionSlices` proves it.

## Auxiliary results

- `finiteDimensional_span_normalizedSlice`: the slices of a right \(K\)-finite
  function span a finite-dimensional space. They are the images of its right
  translates under one linear map.
- `leviHalfCharacter_inv_mul_apply`: for \(f\) left invariant under the
  unipotent radical, \(m \in M(\mathbb A)\), \(p \in P(\mathbb A)\) and
  \(q \in K\),
  \(\delta_P^{-1/2}(m) f(m p q) = \delta_P^{1/2}(p)\,
  (\text{slice of } f \text{ at } q)(m\, m_p)\), where \(m_p\) is the Levi
  part of \(p\). It is `scalarSection_apply_mul` applied to \(mp\).
- `exists_parabolic_compact_of_finite`: an Iwasawa decomposition \(g = pq\)
  with prescribed finite parabolic part. If the finite part of \(g\) is
  \(b_0 q_f\) with \(q_f\) integral, then \(p\) can be taken with finite part
  \(b_0\). The proof uses the archimedean Iwasawa decomposition
  `exists_infinite_iwasawa`.
- `normalizedSlice_mul_blockCompactLevi`: right translation of a slice by a
  block compact point \(x\) is the slice at the compact point \(x q\). The half
  modulus is trivial on \(x\).

## Proof

Left invariance follows from the invariance of \(\omega\) and \(\varphi\).
For the slices, let \(\mathcal V\) be the span of the slices of \(\Theta\). It
is finite-dimensional, stable under right translation by the product \(K_B\)
of the archimedean compact subgroups of the blocks, and its translation orbits
are continuous because \(\Theta\) is. By `productWeightFiniteIdentity`, one
weight \(\beta\) in the span of products of finite weights satisfies
\(\int_{K_B} \beta(x)\, s(mx)\, dx = s(m)\) for all \(s \in \mathcal V\). The
finite weights are dense by `dense_finiteWeights`. Fix \(q_0 \in K\). The
slices of \(\varphi\) lie in the span of the products of finitely many tuples
\(Z\) (`exists_finset_le_span_blockCoefficientProduct`). The finite part of
\(q_0 \kappa a\) is that of \(q_0 a\). Fix its Iwasawa decomposition
\(b_0 q_f\) (`exists_finite_iwasawa`), and decompose
\(q_0 \kappa a = p_\kappa q_\kappa\) with \(p_\kappa\) of finite part \(b_0\).
Let \(T\) be the finite-dimensional space of
`exists_blockCompactAverage_span` for \(Z\), the finite Levi part \(b\) of
\(b_0\), and \(\beta\).

For \(m \in M(\mathbb A)\), the slice of \(\Theta\) at \(q_0\) equals
\(\int_{K_B} \beta(x)\, \Theta(m x q_0)\, \delta_P^{-1/2}(m)\, dx\). The
invariance of \(\omega\) under \(mx \in P(\mathbb A)\) and Fubini on
\(K_B \times K_\infty\) turn this into \(\int_{K_\infty} w_\kappa(m)\, d\kappa\),
where
\[
  w_\kappa(m) = \omega(q_0,\kappa)\, \delta_P^{1/2}(p_\kappa)
  \int_{K_B} \beta(x)\, \bigl(\text{slice of } \varphi \text{ at }
  q_\kappa\bigr)\bigl(m\, x\, (c_\kappa, b)\bigr)\, dx
\]
and \(c_\kappa\) is the archimedean Levi part of \(p_\kappa\). The integrand
on the product is integrable because it is a bounded continuous function times
\(\omega(q_0,\kappa)\). Each \(w_\kappa\) lies in \(T\). By
`Langlands.Archimedean.InductionStages.integral_mem`, so does its integral over
\(\kappa\). Since \(T\) is contained in the block coefficient span, the slice
at \(q_0\) lies there too.

The statement gives the unipotent invariance and the Levi slice condition of a
section of a cuspidal datum (`IsCuspidalDatumSection`) for compact averages of
translated sections. Continuity and right \(K\)-finiteness of \(\Theta\) are
hypotheses. The archimedean smoothness and finite-level invariance required of
a section are not treated here.
