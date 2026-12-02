# Smoothness of \(K_\infty\)-finite functions along an Iwasawa subgroup

The module `Langlands.Global.AdelicIwasawaFiniteSmoothnessProof` proves
`Langlands.Global.IwasawaFiniteSmoothness.iwasawaFiniteSmoothness :
IwasawaFiniteSmoothnessStatement.{u}`. The statement is in
`Langlands.Global.AdelicIwasawaFiniteSmoothnessStatement`, whose page explains it.

## The statement

Let \(F\) be a number field, \(G\) a group scheme over \(F\) with affine total space, locally of
finite type and smooth of relative dimension \(d\), \(p\colon P\to G\) a homomorphism from a group
scheme with affine total space that is a closed immersion, and \(K\) a compact subgroup of
\(G(\mathbb A)\) with \(p(P(\mathbb A))K=G(\mathbb A)\), maximal among compact subgroups. Write
\(K_\infty\) for the inverse image of \(K\) in \(G(\mathbb A_\infty)\). Let
\(f\colon G(\mathbb A)\to\mathbb C\) be continuous, right invariant under an open subgroup of
\(G(\mathbb A_f)\), with right \(K_\infty\)-translates spanning a finite-dimensional space, and such
that \(a\mapsto f(p(a,b)k)\) is plot-smooth on \(P(\mathbb A_\infty)\) for every \(k\in K\) and
\(b\in P(\mathbb A_f)\). Then \(f\) is smooth (`IsAdelicSmoothFunction F G f`).

The proof establishes plot-smoothness of the slice \(x\mapsto f(x,b)\) on \(G(\mathbb A_\infty)\)
for each \(b\in G(\mathbb A_f)\). For every charted space \(M\) modelled on a real normed space \(E\)
and every coordinate-smooth family \(\varphi\colon M\to G(\mathbb A_\infty)\), it shows that
\(x\mapsto f(\varphi(x),b)\) is smooth (`IsPlotSmooth`).

## The proof

1. **Factors** (section `Factors`). The point map of \(p\) acts on the two components separately
   (`infinite_map'`, `AdelicGroupPoints.finite_map`, `GroupSchemeFunctions.map_pair`). Thus
   \[(p(q)k,\;p(q_f)k_f)=p(q,q_f)\,k_f\,k\qquad(\texttt{pair\_mul\_eq}).\]
   Here \(q\) and \(q_f\) are the infinite and finite components of a point of \(P\), and \(k\) and
   \(k_f\) are the corresponding components of a point of \(G\).
   Maximality makes \(K\) the product of its two projections
   (`IsMaximalCompactSubgroup.eq_comap_prod`), so the finite and infinite components of an element
   of \(K\) lie in \(K\) (`ofFinite_finite_mem`, `ofInfinite_infinite_mem`). Applying the factorization
   `IsIwasawaCompact.exists_eq` to \(G(\mathbb A_\infty)\) and \(G(\mathbb A_f)\) inside
   \(G(\mathbb A)\) gives \(G(\mathbb A_\infty)=p(P(\mathbb A_\infty))K_\infty\)
   (`exists_infinite_eq`) and \(G(\mathbb A_f)=p(P(\mathbb A_f))K_f\) (`exists_finite_eq`).

2. **The translation representation** (section `Representation`). Let \(V\) be the span of the
   right translates \(g\mapsto f(g\,k)\), \(k\in K_\infty\) (`translateSpan`). This span is
   finite-dimensional by hypothesis and contains \(f\). Right translation by \(k\in K_\infty\)
   (`translate`) preserves \(V\) and gives a representation `translateRep` of \(K_\infty\) on \(V\).
   In the basis \(v_1,\dots,v_n\) of `Module.finBasis` it becomes a homomorphism
   `translateMatrix` from \(K_\infty\) to the units of \(n\times n\) complex matrices. Every element
   of \(V\) is continuous (`continuous_of_mem_translateSpan`). Each coordinate functional on \(V\) is
   continuous because \(V\) is finite-dimensional, so `translateMatrix` is continuous
   (`continuous_translateMatrix`). Expanding the translate of \(f\) in the basis gives
   (`apply_mul_ofInfinite_eq`)
   \[f(y\,k)=\sum_i\Bigl(\sum_j M(k)_{ij}\,a_j\Bigr)v_i(y),\qquad k\in K_\infty,\ y\in G(\mathbb A),\]
   where \(M(k)\) is the matrix of \(k\) and \(a_j\) are the coordinates of \(f\).

3. **Smooth matrix coefficients** (section `Smooth`). For every Lie group structure on
   \(K_\infty\) modelled on a finite-dimensional space and compatible with its topology, the
   entries of `translateMatrix` are smooth (`contMDiff_translateMatrix_entry`). This is the
   Library theorem `LinearLieGroup.finiteDimensionalUnitHomSmooth`, which proves that a continuous
   homomorphism from a finite-dimensional Lie group to the units of a finite-dimensional real
   Banach algebra is smooth.

4. **Smoothness along \(P\) for the whole span** (section `PlotSmooth`). For \(k_0\in K\) and
   \(q_f\in P(\mathbb A_f)\), every \(v\in V\) has plot-smooth slices
   \(a\mapsto v(p(a,q_f)\,k_0)\) (`slice_mem_of_mem_translateSpan`). On a generator
   \(v=f(\,\cdot\,k)\) this is the hypothesis for \(k_0k\in K\). Plot-smooth functions form a
   submodule, which handles sums and scalar multiples.

5. **Coordinate smoothness through a closed immersion** (section `CoordinateSmooth`). A family of
   points of \(P\) is coordinate smooth when its image under the closed immersion \(p\) is coordinate
   smooth, since every regular function on \(P\) is the restriction of one on \(G\)
   (`coordinateSmooth_of_closedImmersion`, via
   `IsClosedImmersion.isAffine_surjective_of_isAffine`).

6. **The main theorem** (section `Main`). Fix \(b\in G(\mathbb A_f)\), write \(b=p(q_f)k_f\) by
   step 1, and let \(\varphi\colon M\to G(\mathbb A_\infty)\) be coordinate smooth. Smoothness is
   checked at each point \(x_0\in M\).
   - *Matrix realization.* Choose a closed matrix representation \(\rho\) of \(G\)
     (`InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType`). The map
     \(R\) = `matrixRealization F G ρ` from \(G(\mathbb A_\infty)\) to the units of
     \(\mathbb A_{\mathrm{mat}}\) = `ArchimedeanMatrix F N` is a closed linear realization for the
     Library's atlas `smoothChartedSpace F G hsmooth`
     (`isClosedLinearRealization_matrixRealization_of_smooth`). Its images of
     \(G(\mathbb A_\infty)\), \(p(P(\mathbb A_\infty))\) and \(K_\infty\) are closed subgroups of
     \(\mathbb A_{\mathrm{mat}}^\times\). For the first and third this is `isClosed_range` and
     `isClosed_subgroupRange` (\(K_\infty\) is closed, \(K\) being compact). For the second,
     `isClosedEmbedding_affinePointsTarget` makes \(p\) a closed embedding on points. By step 1
     every element of the first image is a product of elements of the other two.
   - *Local factorization.* By `contMDiff_iff_coordinateSmooth`, \(\varphi\) is smooth for the
     atlas, so \(x\mapsto R(\varphi(x))\) is smooth into \(\mathbb A_{\mathrm{mat}}\).
     `LinearLieGroup.exists_local_mul_sections` (module
     `Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition`) gives an open
     \(U\ni R(\varphi(x_0))\) and maps \(\sigma,\tau\), smooth on \(U\), factoring the elements of
     \(R(G(\mathbb A_\infty))\cap U\). On the open set \(W\subseteq M\) where
     \(R(\varphi(x))\in U\), this gives \(Q\colon W\to P(\mathbb A_\infty)\) and
     \(\kappa\colon W\to K_\infty\) with \(\varphi(x)=p(Q(x))\,\kappa(x)\) (\(R\) is injective),
     \(R(p(Q(x)))=\sigma(R(\varphi(x)))\) and \(R(\kappa(x))=\tau(R(\varphi(x)))\).
   - *\(Q\) is coordinate smooth.* \(x\mapsto R(p(Q(x)))\) is smooth on \(W\), so the family
     \(p\circ Q\) is coordinate smooth. The argument passes through the general-linear criterion
     `GeneralLinear.coordinateSmooth_iff_contMDiff` (with `Units.isOpenEmbedding_val`) and
     `MatrixRepresentation.coordinateSmooth_of_postcomp` for the closed representation \(\rho\).
     Step 5 then makes \(Q\) itself coordinate smooth.
   - *\(\kappa\) is smooth.* \(K_\infty\) is a closed subgroup of \(G(\mathbb A_\infty)\), hence
     a Lie group in the charts `subgroupChartedSpace` with `subgroupLieGroup` (module
     `Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion`). Since
     \(x\mapsto R(\kappa(x))\) is smooth at \(x_0\), so is \(\kappa\)
     (`contMDiffAt_subgroup_of_val`). By step 3 the entries \(M(\kappa(x))_{ij}\) are smooth
     at \(x_0\).
   - *Conclusion.* Steps 1 and 2 give the following equality for \(x\in W\).
     \[f(\varphi(x),b)=f\bigl(p(Q(x),q_f)\,k_f\,\kappa(x)\bigr)
       =\sum_i\Bigl(\sum_j M(\kappa(x))_{ij}\,a_j\Bigr)\,v_i\bigl(p(Q(x),q_f)\,k_f\bigr).\]
     Each \(x\mapsto v_i(p(Q(x),q_f)\,k_f)\) is smooth on \(W\) by step 4 applied to the plot
     \(Q\), since \(k_f\in K\). So \(x\mapsto f(\varphi(x),b)\) is smooth at \(x_0\) on \(W\). As
     \(W\) is an open neighbourhood of \(x_0\), it is smooth at \(x_0\) on \(M\)
     (`contMDiffAt_subtype_iff`).

## Relation to the slice criterion

The derived statement isolates the smoothness argument for the adelic slice criterion in the
Library. The proof obtains smooth local sections in a closed matrix realization using the
Lie algebra identity \(\mathfrak g=\mathfrak p+\mathfrak k\), proved by bounding Hausdorff
dimension (`lieSubmodule_eq_sup_of_forall_mul`). Closedness of \(K_\infty\) gives its Lie group
structure. The convolution theorem `finiteDimensionalUnitHomSmooth` then makes the matrix
coefficients smooth in the chosen basis of the translation span.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). See I.2.5 (p. 26) for smooth functions on \(G(\mathbb A)\) and I.2.17
  (pp. 37–38) for the slice criterion.
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
