# Mixed comparison using stable rows at finite places

This criterion is for the singular passage in Arthur, *A stable trace
formula I*, §6, pp. 86–87, Local Theorem 1′ and Propositions 6.1–6.2.
The stable subtraction is that of *A stable trace formula III*, §3,
pp. 34–38, (3.5)–(3.7). Local passage uses the methods of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.4, pp. 401–405, and V.1.11, pp. 489–490, (1)–(4).

## Inputs

At finitely many nonarchimedean places \(w\) in characteristic zero take
source Levi inclusions \(L_w:M_w\to X_w\), stable sources \(S_w\), an
available `LocalTriplet` on each ambient group, and sets \(Z_w\) of germ
centres satisfying `GermCentreCover`. Write \(D_w\) for `stableSourceGeom`
and \(r_w(i)\) for the normalized stable row, the sum with coefficient one
over the rational representatives in the stable class with the given Haar
coordinates. At finitely many real places \(v\) take induced Levi spaces
and orbital data with finite geometric outer order on supported ambient
components and `kEquiCharts`. Use the spaces \(E_v\) of equisingular
geometric distributions tensored with the dual Haar lines. A measured
regular real input is a common regular evaluation tensored with the Haar
coordinate, as in `kMeasuredRegular`.

Let \(H,G\) be multilinear forms on these families of spaces. For every
tuple of centres \(a\) in the \(Z_w\) impose two conditions.

* When each finite input belongs to the space over \(a_w\), all real
  slices of both forms satisfy `kEquiLocal`.
* At any measured regular real tuple \(y\), each slice of \(H-G\) at
  \(w\) satisfies `MixedStableGermSlice` at \(a_w\) whenever every other
  finite input is over its centre or is an ambient regular stable row.

`MixedStableGermSlice` means that the slice on \(D_w\) is the first
component of a pair in `stableGermCorrections` whose second component
vanishes as a germ on the ambient regular indices. Thus the total
correction cancels. Each weighted term uses a stable equisingular
expansion. Its correction includes intermediate and top evaluations, or
only the top evaluation on a test in the stable kernel with the indicated
local stability and stable germ induction hypotheses. The decomposition
and cancellation neighbourhood may depend on the other inputs.

## Conclusion

`MixedStableGermStatement` asserts \(H=G\) if and only if, for every such
\(y,a\), eventually in the product of the `regularNear` filters at \(a_w\),
for tuples of ambient regular indices one has
\[
 H((r_w(i_w))_w,y)=G((r_w(i_w))_w,y).
\]
These are the original stable rows. The real input spaces here are the
full measured `kEquiGeom` spaces. The criterion does not identify actual
compound forms or prove regular comparison, real stable descent or the
slice hypotheses. It uses no global stabilization or twisted local
stabilization theorem.
