# Weighted bounds for compact families of functions

Let \(K\) be compact and \(X\) be a set. Suppose a family \(f_k:X\to\mathbb C\)
has finite-dimensional complex span, and \(k\mapsto f_k(x)\) is continuous
for every \(x\in X\). Fix a nonnegative weight \(w:X\to\mathbb R\). If each
\(f_k\) satisfies \(|f_k(x)|\le B_k w(x)\) for all \(x\), there is a single
nonnegative \(B\) with \(|f_k(x)|\le B w(x)\) for all \(k\) and \(x\).
`exists_uniform_weighted_bound_of_finiteDimensional_span` proves the bound,
and `compactFamilyWeightedBound` proves `CompactFamilyWeightedBoundStatement`.

The proof chooses a finite basis of the span from the functions in the
family. The span is given the topology inherited from the product
\(\mathbb C^X\), so pointwise continuity makes the family continuous as a
map into its span. Each basis coordinate is a continuous linear functional
on this finite-dimensional Hausdorff space and is bounded on the compact
parameter space. If the basis functions have bounds \(B_i w\) and the
coordinate norms are bounded by \(D_i\), the triangle inequality gives
the common bound with \(B=\sum_i D_i B_i\).

This finite-dimensional argument applies to the family of normalized Levi
slices when each slice has its own Siegel bound with a shared height and
modulus weight. For the pointwise estimate in
`AdelicSquareIntegrableInducedSiegelDecayReduction`, \(X\) can consist of
pairs \((a,m)\) with \(m\) a norm-one Siegel point at coordinate \(a\).
The weight at \((a,m)\) is \(\delta(a)^{1/2}/\sigma_M(m)^n\).
