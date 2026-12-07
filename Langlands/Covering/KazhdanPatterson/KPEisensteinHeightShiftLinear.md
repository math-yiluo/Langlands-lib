# A linear family of height-shifted inducing sections

`Langlands.Covering.GenuineAutomorphic.iwasawaHeightShift d a g` is the real
number
\[
  \sum_j d_j\bigl(\log\|t_j(ga)\|-\log\|t_j(g)\|\bigr)
\]
for \(d\in\mathbb R^r\) and \(a,g\in\mathrm{GL}_r(\mathbb A_K)\), with
\(\|t_j\|\) the idele norms of the Iwasawa diagonal entries.
`exists_norm_iwasawaHeightShift_le` bounds its absolute value uniformly in
\(g\) for fixed \(d,a\). The increment is left invariant under the upper
triangular subgroup, so Iwasawa factorization reduces the bound to the
standard maximal compact subgroup. Continuity gives a bound on that compact
set.

For a section \(f\) in `kpEisensteinSections`, the theorem
`Langlands.KazhdanPatterson.exists_kpEisensteinHeightShiftLinear` constructs a
complex linear map \(s\) from \(\ell^1(\mathbb N,\mathbb C)\) to functions on
the cover. With \(t(x)=\texttt{iwasawaHeightShift}(d,a,p(x))\) for the cover
projection \(p\), it has the formula
\[
  (s(q))(x)=f(x)\sum_{k\geq0}t(x)^k\,\frac{q_k}{\sqrt{k!}}.
\]
Absolute convergence permits addition and scalar multiplication inside the
sum. The smooth real-variable profile of the series preserves section
membership by `iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections`.
The uniform bound \(|t(x)|\leq R\) and `norm_tsum_factorialWeighted_le`
give \(|(s(q))(x)|\leq \sqrt{\exp(R^2)}\,\|q\|_1|f(x)|\) simultaneously
for all \(q,x\).

The factorial weights in `FactorialWeightedSeries` make the exponential
multiplier \(\exp(zt(x))f(x)\) a specialization \(s(q(z))\) of this family
along the holomorphic map \(q(z)_k=z^k/\sqrt{k!}\).
