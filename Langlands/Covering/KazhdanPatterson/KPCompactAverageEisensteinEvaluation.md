# Compact averages of Eisenstein sections

`KPCompactAverageEisensteinEvaluationStatement` concerns positive rank, finite coefficient group, the closed standard representation, and a smooth scheme model equipped with an adelic differential commutator. Fix an inducing character and its exponent. Assume a scalar meromorphic continuation on the common regular set \(U\) for all smooth inducing sections, agreeing with the series of the canonical flat family on the convergence chamber.

Let \(B\) be a compact subgroup projecting into the standard compact subgroup, \(m\) a finite Borel measure on it, and \(a\) a continuous complex weight. Write
\[
  A f(g)=\int_B a(b)f(gb)\,dm(b).
\]
For each inducing section \(f\), the average \(Af\) is an inducing section, and \(E_\nu(Af)=A(E_\nu f)\) on \(U\). Suppose also that on an open set \(W\), \(q\) is continuous and \(G_\nu(g)\) is holomorphic in \(\nu\) for each \(g\), with \(G_\nu(g)=q(\nu) E_\nu f(g)\) on \(W\cap U\). For every fixed \(g\) and \(x\in W\), the values \(G_z(gb)\) are bounded uniformly in \(b\in B\) and \(z\) in some neighborhood of \(x\).

## Proof

The proof `kpCompactAverageEisensteinEvaluation` uses `kpFixedLevelCompactOrbit` to lift \(b\mapsto f(\cdot b)\) to a continuous map \(v\) into one fixed-level section space. The ambient derivative coordinates induce its ambient topology and have closed range in a product of Banach spaces. The additive uniformity thus makes the ambient space complete, and the section space is a closed subspace. By `exists_hasWeakIntegral_of_continuous_hasCompactSupport` the function \(b\mapsto a(b)v(b)\) has a weak integral there. Applying ordinary point evaluations identifies its underlying function with \(Af\).

Right translation by \(b\) commutes with flat twisting by `flatBorelFamily_comp_right_of_mem_standardCompact`. This proves equivariance on the chamber by associativity in the defining sum, hence on \(U\) by `IsMeromorphicOn.eqOn_of_eqOn_open`. Applying the continuous linear functional `kpContinuedEisensteinEvaluation` to the same weak integral now proves the averaging identity. Finally `exists_locally_uniform_bound_of_meromorphic_evaluations` applies to the compact family \(v\) and its regularizations \(G_z(gb)\), with the required scalar identities supplied by equivariance.
