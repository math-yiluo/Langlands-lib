# The common factor outside a finite set

Two observations about restricted families explain why one can keep the same
outside factor when expanding several spherical sections. The inputs are the
factorization condition `HasKPInfiniteFactor`, the formula for `kpSectionAverage`,
and the coordinate operations on `RestrictedProductCocycleData`.

## Passing through the average

Write \(F\) for the finite places. On a restricted family \(x\), write \(x_F\)
and \(x_\infty\) for the restrictions extended by the identity. Write \([x]\)
for the image under `coverMap`. Over a totally complex field, `average_factor`
shows that the section average has the form
\[
 b(x_F)\,a([x_\infty])
\]
if the original section has infinite factor \(a\) and transforms on the left by
scalars under the power center. Here \(b\) is a function of restricted families.

Indeed, lift a representative of each averaging coset to a family \(z\) in the
local torus subgroups. The infinite part \([z_\infty]\) lies in the power center
by the finite support criterion, since every complex unit has an \(n\)-th root
and there are only finitely many infinite places. The parts supported on disjoint
sets commute, so the integrand uses the section at
\([z_\infty]([z_F][x_F])[x_\infty]\). Power center covariance and the prescribed
factorization extract the same \(a([x_\infty])\) from each integrand. Integrating
the remaining scalar gives \(b\). The argument never divides by \(a\).

## Simultaneous exchange of outside coordinates

`slots` inserts variables at the finite places of \(S\), through chosen local
group isomorphisms, into an arbitrary restricted family. The resulting images
cover the adelic group. Updating one variable gives `replaceAt`, and multiplying
one variable on the right gives right translation by its local embedding.

Suppose two functions have the displayed form with the same \(a\), are fixed on
the right by the lifted level away from \(S\), and satisfy the identity preserving
the product of their two evaluations when a single finite coordinate outside
\(S\) is exchanged. `slots_line` exchanges **all** the remaining coordinates at
once. For a given pair of families, only finitely many finite places outside
\(S\) fail to have both entries in the lifted level. Apply the single-place
identity by induction on this finite set. The other finite discrepancies are
absorbed by right invariance, keeping the infinite coordinates unchanged. Finally
the infinite factors can be interchanged in the product because they are
evaluations of the same function. This yields the mixed identity required by
`TensorInterpolation.exists_tensor_image`.
