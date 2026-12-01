# Bounds for a family of translated Levi restrictions

Module `Langlands.Global.AdelicRelativeTruncationSliceBounds` works with a
standard parabolic \(P_J=M_JU_J\) of the standard parabolic family of a
connected reductive group \(G\) over a number field, the Levi inclusion
\(j:M_J\to G\), a maximal compact subgroup \(K\) of \(G(\mathbb A)\) and a
closed matrix embedding \(\rho\) of \(G\). The ordinary truncation on \(M_J\)
uses the projected compact \(K_J=\pi(P_J(\mathbb A)\cap K)\) of
`StandardParabolicFamily.projectedLeviCompact`, which gives the Iwasawa
decomposition for the minimal standard parabolic of \(M_J\) by
`StandardParabolicFamily.projectedLevi_isIwasawaCompact`. The heights on
\(M_J\) are those of the restricted embedding \(\rho\circ j\).

## Linearity

`ArthurTruncation.truncation_const_mul` shows that Arthur's truncation
`ArthurTruncation.truncation` commutes with multiplication by a complex
constant: the constant leaves each constant-term integral, and then each
signed coset sum.

## Finite-dimensional spans

`StandardParabolicFamily.finiteDimensional_span_centralTranslates` considers
an automorphic form \(\phi\) on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\)
(`StandardParabolicFamily.IsAutomorphicOn`) and any family \(z_a\) of points of
the positive central torus of \(M_J\) (`positiveCentralTorusPoints`). The left
translates \(x\mapsto\phi(z_ax)\) span a finite-dimensional space. The proof
applies the split-component finiteness of constant terms,
`constantTermSplitComponentFiniteness`, with the parabolic \(P_J\) on both
sides. The constant term of \(\phi\) along \(U_J\) is \(\phi\) itself: the
quotient of \(U_J(\mathbb A)\) by its rational points is compact with a
probability measure, and \(\phi\) is left invariant under \(U_J(\mathbb A)\).

The private lemma `finiteDimensional_span_twoSidedSlices` combines a
finite-dimensional span of left translates \(\phi(z_a\,\cdot)\) with one of
right translates \(\phi(\cdot\,k_b)\). The functions
\(x\mapsto\phi(z_a\,j(x)\,k_b)\) then span a finite-dimensional space.
Choose finitely many \(k_{b_i}\) whose right translates span the right
translate space. Each two-sided slice is the restriction along \(j\) of a
function in the finite sum of the images of the left translate space under
right translation by the \(k_{b_i}\).

The private lemma `exists_sliceCoordinates` gives coordinates for a family
\(v_a\) with finite-dimensional span. It fixes finitely many members \(v_{u_i}\)
forming a basis, a finite set \(s\) of points, and a constant \(C\ge 0\). Every
\(v_a\) is \(\sum_i c_i v_{u_i}\), and \(|c_i|\le CB\) whenever \(|v_a|\le B\) on
\(s\). The finite set comes from injectivity of evaluation at finitely many
points (`Archimedean.FiniteFunctionSpaces.exists_finset_eval_injective`). The
constant is the operator norm of a left inverse of this evaluation, composed
with the basis coordinates.

## The estimate for one Levi

`StandardParabolicFamily.exists_threshold_centralSlice_bound` fixes the data
of \(G\), \(K\), \(\rho\) and the index \(J\). It gives a threshold \(c\) with the
following property. Take \(T\) with \(\beta(T)>c\) for every simple root
\(\beta\) of \(M_J\), an automorphic form \(\phi\) as above, compact factors of
\(M_J\) with compact subgroup \(K_J\), a point \(T_1\), and a family \(z_a\) of
points of \(M_J(\mathbb A)\) whose images lie in the positive central torus.
Then there is \(r\ge 0\), and for every \(n\) a constant \(B\), such that

\[
\bigl|\Lambda^{T}_{M_J}\bigl(v\mapsto\phi(j(z_a)\,j(v)\,k)\bigr)(y)\bigr|
\le B\,\|j(z_a)\|_{\ge 1}^{\,r}\,\|y\|^{-n}
\]

for all \(a\), all \(k\in K\), and all norm-one points \(y\) of the Siegel set
of \(M_J\) for \(K_J\) at \(T_1\). Here \(\Lambda^T_{M_J}\) is the truncation on
\(M_J\), \(\|j(z_a)\|_{\ge1}\) is `adelicHeightAtLeastOne`, and \(\|y\|\) is
`adelicSourceNorm` for \(\rho\circ j\).

The threshold is that of the restricted rapid decay
`ArthurTruncation.iwasawaTruncationRapidDecay` for \(M_J\), \(K_J\) and
\(\rho\circ j\); it is chosen before \(\phi\). The proof proceeds as follows.

1. The two-sided slices \(v_{a,k}(x)=\phi(j(z_a)\,j(x)\,k)\) span a
   finite-dimensional space. The central translates are handled by
   `finiteDimensional_span_centralTranslates`, the translates by \(K\) by
   `finiteDimensional_span_compactTranslates`, and the two are combined
   as above. Fix coordinates with a basis \(v_{u_i}\), a finite set \(s\) and a
   constant \(C\).
2. Moderate growth of \(\phi\) on the compact set \(j(s)K\)
   (`RepresentationGrowth.HasModerateGrowthFunction.exists_compact_mul_le_height`)
   bounds \(|v_{a,k}|\) on \(s\) by \(B_s\|j(z_a)\|_{\ge1}^{r}\). The coordinates
   of \(v_{a,k}\) are then bounded by \(CB_s\|j(z_a)\|_{\ge1}^{r}\).
3. Each slice is automorphic on \(M_J(F)\backslash M_J(\mathbb A)\) for one
   maximal compact of \(M_J(F_\infty)\). The right restrictions
   \(m\mapsto\phi(j(m)k)\) are automorphic by
   `StandardParabolicFamily.exists_leviCompact_isAutomorphicOn_slices`. Left
   translation by the central point \(z_a\) preserves automorphy, with
   conjugation by \(z_a\) acting trivially. By
   `rationalAutomorphicRealization` and `adelicAutomorphicUniformGrowth`,
   each basis slice is the evaluation of a function with uniform moderate
   growth, the hypothesis of restricted rapid decay.
4. Truncation is linear (`ArthurTruncation.truncation_finsetSum` and
   `ArthurTruncation.truncation_const_mul`). The truncation of \(v_{a,k}\) is therefore the
   combination of the truncations of the basis slices with the bounded
   coordinates. For each \(n\), restricted rapid decay bounds every basis term
   by a constant times \(\|y\|^{-n}\) on the norm-one Siegel set.

The basis, the finite set and the exponent \(r\) do not depend on \(n\).

## Sources

J. Arthur, *An introduction to the trace formula* (2005), Proposition 13.2(a),
printed p. 71 (volume PDF p. 83), states rapid decrease of \(\Lambda^T\varphi\)
on Siegel sets; the definition of rapid decrease is on printed p. 70. The
estimate here applies the Library version of that result to the Levi
\(M_J\). The registered volume is
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), printed p. 318 (volume PDF p. 327), expands
constant terms along the split component as finite sums with automorphic
coefficients on the Levi, and reduces integrals of relative truncations to
integrals of truncations of these coefficients on the Levi. The module replaces this explicit polynomial-exponential
expansion by finite-dimensionality of the span of translates, finite
evaluation coordinates and moderate growth. The registered volume is
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
