# The middle rectangle

`middleRectangle` proves `MiddleRectangleStatement`, the middle rectangle
of AGIKMS, Theorem 3.4.2, pp. 73–76 (Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3): existence and uniqueness of the
four values, bijectivity of the across-orders value and of the quotient
value, and the pointwise identity at the specialization.

The proof has two steps. `middleRectangle_of_rowComparison` proves that
`RowComparisonStatement` implies `MiddleRectangleStatement`; it is the
content of this file and is described below. `middleRectangle` applies it
to `rowComparison`, the proof of the row comparison in the module
`RowComparisonProof`.

The proof never evaluates the normalized operator for the refined
permutation \(\tau\) on the unsorted data \((\pi,s)\), the dotted arrow of
the diagram, which can be singular there. It uses only a restricted
presentation of that operator along the outer variable, supplied by the
row comparison, and cancels its denominator as an entire function.

## Notation

\(D\) is the flattened shape `B.flatten S`, \(\pi\) is `firstBlocks`, the
outer permutation \(\sigma\) induces \(\tau\) = `refinedPermutation B S σ`
on flattened indices, and the outer variable \(t\in\mathbb C^{B}\) shifts
every exponent of row \(g\) by \(t_g\): the parameters are
\(u(t)\) = `refinedParameter B S v t`, and \(u(0)\) is `firstParameter B S v`
by definition. The orders \(r,r'\) are those of the statement; reading in
order \(r\) means applying \(r^{-1}\) to the data.

## The four values

* \(U\): `acrossOrders_bijective` (module `MiddleRectangleUpper`) gives
  existence, uniqueness and bijectivity from the two order hypotheses.
* \(R\): `quotientValue_existsUnique`. Every row quotient \(J_g\) is
  irreducible and unitarizable by `UnitaryRowQuotients`, and admissible
  because every irreducible smooth representation of \(\mathrm{GL}_n\) is
  (`CuspidalSupport.cuspidalEmbedding`). Then `unitaryIsomorphism` gives
  holomorphy of the normalized operator for \(\sigma\) on \(J\) at \(0\)
  and bijectivity of its value.
* \(A\), \(A'\): `reorderingNonzero`, applied to \((D,\pi,u(0),r)\) and to
  \((\tau D,\tau\pi,\tau u(0),r')\). The blocks are irreducible, admissible
  and tempered by `TemperedRows`.

## The identity

Write \(d_t\) = `fromRows … t` and \(d'_t\) = `fromPermutedRows … σ t`.
`RowComparisonStatement` provides a restricted presentation \(P\) of the
normalized operator for \(\tau\) on \(\pi\) along \(u\) and, for the
presentation \(Q\) of the normalized operator for \(\sigma\) on \(J\) given
by `unitaryIsomorphism` (regular at \(0\)),
\[
  Q_{\mathrm{den}}(t)\, d'_t\circ P_{\mathrm{num}}(t)
    = P_{\mathrm{den}}(t)\, Q_{\mathrm{num}}(t)\circ d_t
  \quad\text{for all } t .
\]
By uniqueness of normalized values, \(R=Q(0)\). The composite \(A'U\)
satisfies `IsNormalizedTo` for \(\tau r\) by `acrossOrders_comp_reordering`.
The identity \(d'_0A'Uf=Rd_0Af\) is then the case
\(t_0=0\) of `rectangle_core`, applied with \(\kappa\) the set of rows.
After sorting by \(r\), coordinate \(i\) of the parameter is
\(t_{g(i)}+c_i\), where \(g(i)\) is the row of the entry \(r(i)\) and \(c_i\)
its real exponent; `affine_of_index` writes this in the affine form that
`rectangle_core` requires.

### `rectangle_core`

`rectangle_core` holds for any irreducible admissible tempered blocks
\(\pi\) on a shape \(D\), any permutation \(\tau\), and any family of
parameters \(u(t)\), \(t\in\mathbb C^\kappa\), whose sorted form
\(r^{-1}u(t)\) is affine in \(t\) with integer slopes, at a point \(t_0\)
where \(r\) orders \(\operatorname{Re}u(t_0)\) weakly decreasingly. The maps
\(d_t,d'_t\) out of \(I(\pi,u(t))\) and \(I(\tau\pi,\tau u(t))\) are only
required to act on compact charts by entire families (`IsChartEntire`).
The proof runs as follows.

1. The sorted data \((r^{-1}\pi,r^{-1}u(t_0))\) have weakly decreasing real
   exponents, so by `temperedHolomorphy` (through
   `normalizedHolomorphic_of_antitone`) the normalized operators for
   \(r\) and for \(\tau r\) are holomorphic there. `exists_restricted_value`
   restricts their presentations along \(t\mapsto r^{-1}u(t)\) with
   `RationalFamily.affineRestrict`, giving restricted presentations
   \(R_1\) (for \(r\)) and \(R_3\) (for \(\tau r\)) that are regular at
   \(t_0\), with numerators at \(t_0\) equal to the denominators times the
   values \(V_1,V_3\).
2. `exists_restrictedPresentation_transport` moves \(P\) to a restricted
   presentation \(R_2\) of the operator for \(\tau\) on the data
   \(r(r^{-1}\pi)\), with the same denominator; its numerator agrees with
   that of \(P\) after the identifications `inducedCast` along
   `permutedShape_undoSort` and `permutedShape_sort_mul`
   (\((\tau r)\circ r^{-1}\) on the sorted data is \(\tau\) on the original
   data).
3. The restricted cocycle relation (`restrictedCocycle` for
   `normalizedCocycle`) gives
   \(R_{3,\mathrm{den}}\,R_{2,\mathrm{num}}R_{1,\mathrm{num}}
   =(R_{1,\mathrm{den}}R_{2,\mathrm{den}})\,R_{3,\mathrm{num}}\).
   Together with the hypothesis on \(P\) and \(Q\), the linear-algebra
   lemma `rectangle_cleared` yields, for every \(t\) and \(x\),
   \[
     P_{\mathrm{den}}(t)\bigl[(R_{1,\mathrm{den}}Q_{\mathrm{den}})(t)\,
       d'_t R_{3,\mathrm{num}}(t)x\bigr]
     = P_{\mathrm{den}}(t)\bigl[R_{3,\mathrm{den}}(t)\,
       Q_{\mathrm{num}}(t)\,d_t R_{1,\mathrm{num}}(t)x\bigr]
   \]
   (with the identifications of step 2 suppressed).
4. Both bracketed families are chart-entire: numerators of rational
   families are (`isChartEntire_num`), identifications along equal data
   act by one fixed map (`isChartEntire_inducedCast`), and the class is
   closed under composition and multiplication by entire functions.
   `IsChartEntire.eq_of_smul_eq` cancels \(P_{\mathrm{den}}\), an entire
   function that does not vanish identically: the difference of the chart
   matrices is an entire family vanishing on the open set where
   \(P_{\mathrm{den}}\neq0\), hence everywhere. So the bracketed identity
   holds at \(t_0\).
5. At \(t_0\) the denominators \(R_{1,\mathrm{den}},R_{3,\mathrm{den}},
   Q_{\mathrm{den}}\) are nonzero; `rectangle_values` divides them out and
   gives \(d'_{t_0}V_3f=Q(t_0)d_{t_0}V_1f\) after the identifications. By
   `IsNormalizedValue.unique`, the reordering value \(A\) is the transport of
   \(V_1\) and the map \(W\) normalized for \(\tau r\) is the transport of
   \(V_3\), which is the claim \(d'_{t_0}Wf=Q(t_0)d_{t_0}Af\).

## Auxiliary results

* `IsChartEntire`: a family of maps \(I(\pi,\theta(t))\to I(\pi',\theta'(t))\)
  acts on compact restrictions through linear maps of the compact charts
  whose values on every fixed chart vector form an entire family. The file
  proves its closure properties and the cancellation lemma
  `IsChartEntire.eq_of_smul_eq`.
* `isChartEntire_fromRows`, `isChartEntire_fromPermutedRows`: the induced
  row maps act on compact charts by one linear map independent of the outer
  parameter (`inverseCompactChart` and `compactBlockMap`), so they are
  chart-entire.
* `exists_restrictedPresentation_transport`, `normalizedValue_heq`:
  transport of restricted presentations and normalized values along
  equalities of shapes, blocks, permutations and parameters.
* `permutedShape_sort_mul`, `permutedBlocks_sort_mul_heq`,
  `permutedParameter_sort_mul_heq`: sorting by \(r^{-1}\) and then permuting
  by \(\tau r\) is permuting by \(\tau\).
