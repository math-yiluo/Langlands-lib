# A common Whittaker normalization for the right rectangle

The right rectangle of Theorem 3.4.2 in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §3.4, pp. 72–73,
uses the same normalized map in the two orders of the inducing factors.
After induction within the original Levi the map must have the
normalization of §1.9, p. 28. `RowNormalizationStatement` formulates this
compatibility for the nonarchimedean GL strings. Its analytic hypothesis
is `GenericIntertwining.BlockModels.JacquetExistence`.

Assume a positive rank, a continuous field involution preserving the
additive character, the numerical match of the rows and the specified
refinement $\rho$ of the outer permutation $\sigma$. Start with irreducible
admissible tempered factors, the actual pinned and permuted row data of
`IsMatchedRows`, and existence of block equivalences at each weight.
The statement gives a choice $e$ satisfying `IsCommonNormalization`.

* In row order the tensor identification for $\rho$ preserves a nonzero
  Levi Whittaker functional.
* In decreasing order of the global exponents the reordered maps give
  the same normalization for $r^{-1}\rho\theta(r)$, where $r$ is the
  second order permutation.
* Every descent $b$ along the individual row maps satisfies
  `IsNormalizedLeviQuotient`. Thus its tensor is obtained from a map on
  the tensor of the row standard modules normalized by a Whittaker
  functional there.

The first two conditions can be compared by choosing a nonzero Whittaker
functional on each tempered factor and scaling the individual equivalences
to identify these functionals after pinned transport. Their product is
independent of the order used to write the tensor. For the last condition
the corresponding functionals on an entire row come from the Jacquet
family evaluated at its **real row exponents**. The change of variables
on p. 66, expressed by `PinnedJacquetStatement`, explains why the same
choice of scalar works at these exponents. The tensor of the row maps
descends by the defining equations of `IsPinnedRows` and `IsRowDescent`.
The statement does not assert existence of the descended maps for arbitrary
input row maps. In the main diagram they come from the row projections.
This file states the compatibility and does not give its proof.
