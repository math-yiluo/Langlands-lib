# Superdiagonal decomposition of strict upper skew tensors

Let \(C\) be a geometric chart of positive size for a finite-dimensional rational algebra \(A\). Let \(S\) be a coefficient field with an embedding `e : S →ₐ[ℚ] PadicAlgCl p` and a scalar map `f : BaseField p →ₐ[ℚ] S` satisfying `e.comp f = baseEmbedding p`. This compatibility ensures that the position projections defined over the base field act by the same entry masks on the geometric matrices of \(S \otimes_{\mathbb Q} A\).

The reversal and transpose in the chart involution preserve each superdiagonal. The matrix position projections therefore preserve skew tensors and give the maps `upperSkewDegreeProjection`. For a given entry \((k,l)\) with \(k\le l\), exactly the degree \(l-k\) contributes that entry. Entries below the diagonal vanish on all strict upper tensors. These facts show that summing the projections recovers the original tensor and that projecting a sum of homogeneous tensors recovers its components.

The resulting `upperSkewGrading` is a linear equivalence with the finite product of the superdiagonal spaces. Degree zero has only the zero tensor because the domain is strictly upper triangular. The equivalence identifies agreement in all degrees less than \(d\) with membership of the difference in `upperTensorFiltration` at degree \(d\).
