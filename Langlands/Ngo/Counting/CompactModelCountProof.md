# Counting fixed points of the twisted model Frobenius

`Langlands.Ngo.Counting.compactModelCount` proves
`CompactModelCountStatement` from `Langlands.Ngo.Counting.CompactModelCount`.
Let \(X\) be separated of finite type over \(k=\mathbf F_q\), let
\(e\) be a finite-order \(k\)-automorphism, and take \(\ell\) different
from the characteristic. Write \(\Phi\) for the base change to \(\bar k\)
of \(e\) followed by the \(q\)-power Frobenius. The formula is
\[
  \sum_{i\in\mathbf Z}(-1)^i
    \operatorname{Tr}\bigl(\Phi^*\mid H^i_c(X_{\bar k},\overline{\mathbf Q}_\ell)\bigr)
  = \#\{x\in X(\bar k)\mid e(x)=\sigma x\},
\]
where \(\sigma\) is geometric Frobenius. The right side uses
`frobeniusFixedPoints e 1` throughout.

This comparison for Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 8.1.6, is derived from `weilPointCount` in
`WeilConjectures.TraceFormula.Statement` and the trace and base change
results of the same package at `a25955cde4f85f67bef3149a6efc3efe20c22132`.
The proof first works in the endomorphism ring of the tensor unit over
the geometric point.

## Identifying the Weil unit

`pullUnit` identifies the pullback of the Weil unit along an equivariant
map with the Weil unit on its source. The underlying isomorphism is the
monoidal unit comparison for pullback. Compatibility with the two
Frobenius structures follows from the unit comparison for a composite
and transport along the equivariance equation.

Geometric base change also uses the trivialization of Frobenius pullback.
`trivialization_unit` computes this trivialization on the unit by
adjunction, using its prescribed value on the coefficient ring.
`frobenius_unit` applies the computation to iterated Frobenius, and
`derived_frobenius_unit` passes to the derived pullback on the unit in
degree zero. In `baseUnit` the base change comparison is expanded along
the projection to the original scheme. After this computation, the unit
comparisons for the two composites agree by the equation relating their
scheme maps. Thus geometric base change gives the Weil unit for the
twisted model Frobenius.

## Proper schemes

For \(X\) proper over \(k\), `proper_count` applies
`homologyUnitEndRingHom_weilStalkTraceAlternatingSum_weilLowerShriek`
from `WeilConjectures.TraceFormula.ShriekTraceFunctionFibre` to the
structure map and the distinguished geometric point of the base.
`point_square` identifies the geometric fibre with the whole base
change. The trace at the point is the cardinality by `weilPointCount`
at exponent one, mapped into the unit endomorphism ring.

On the fibre side `pow_unit` computes the first iterate, and `baseUnit`
and `pullUnit` identify the resulting object with the Weil unit for
\(\Phi\). `trace_congr` applies invariance of Frobenius trace under the
isomorphism induced on compact cohomology. This gives the cardinality as
the categorical trace of `compactFrobenius` on the geometric unit.

## A compactification carrying the action

The fibre comparison above requires a proper structure map. To apply it
to a general \(X\), choose \(m>0\) with \(e^m=1\) and a Nagata
compactification \(j_0\colon X\hookrightarrow B\). `orbit_immersion`
forms the map
\[
   f\colon X\longrightarrow B^m,\qquad
   f_i=j_0\circ e^i\quad(0\le i<m)
\]
over \(k\). Projection to coordinate zero recovers \(j_0\), so \(f\) is
an immersion. Cyclic permutation \(d\), with \(i\)-th output the
\((i+1)\)-st input modulo \(m\), intertwines \(e\) and \(f\). Its
\(m\)-th power is the identity, as checked on each projection.

`stable_open` takes the scheme-theoretic image \(C\) of \(f\). This is
proper as a closed subscheme of the finite product. Quasi-compactness of
\(f\) follows from quasi-compactness over the base and separatedness of
the product over the base, so \(X\to C\) is an open immersion.
For the inclusion \(a\colon C\to B^m\), the kernels of \(a\) and \(f\)
agree. Functoriality of these kernels and \(d\circ f=f\circ e\) give
\(\ker a\leq\ker(d\circ a)\). Thus `image_lift` lifts \(d\circ a\)
through \(a\). `image_iso` does the same for the inverse and cancels the
monomorphism \(a\) to check the inverse laws. The resulting automorphism
of \(C\) restricts to \(e\) and has finite order.

## Removing the boundary

The reduced closed complement \(Z\) also carries a finite-order
automorphism, given by `reducedComplIso`. `card_add` partitions the
finite set of twisted fixed points of \(C\) by membership of their
underlying point in the open image. Each geometric point factors through
the corresponding immersion. For \(Z\) this uses reducedness of the
field-valued source. The lift is unique by monicity and satisfies the
fixed-point equation by `exists_frobeniusFixedPointsMap_eq`.

After base change the two ranges are still complementary, since each
is the inverse image of its original range. The base changed immersions
intertwine the model Frobenii. `unit_add` and `trace_add` use
`WeilBoundedConstructible.trace_compactFrobenius_eq_add` and `pullUnit`
to split the categorical trace in the same way. `model_count` applies
the proper formula to \(C\) and \(Z\), then cancels the common boundary
term.

## Passing to linear traces

`trace_compact` uses `WeilBoundedConstructible.compactFrobenius_eq` on
the unit. The resulting map is `compactUnitMap`, the proper pullback
followed by the monoidal identification of the pulled-back unit.
`trace_graded` carries the categorical trace through the monoidal
inclusion into the derived category over the geometric point. A finite
decomposition into shifts of the unit supplies the degree set for
`trace_eq_pointScalar_sum` from `WeilConjectures.TraceFormula.PointTrace`.
It also gives finite dimensionality in every degree. Outside that set
the graded pieces are zero by vanishing of morphisms between distinct
shifts of the unit, so the finite sum equals the `finsum` over all
integers.

`compactMap` in cohomological degree \(i\) uses `gradedHom` at
\(n=-i\). Reindexing by negation preserves `Int.negOnePow`, giving
the scalar `compactTrace`. The scalar map to unit endomorphisms
preserves natural numbers and is injective over \(\bar k\). This
recovers the asserted equality in `PadicAlgCl ℓ`.
