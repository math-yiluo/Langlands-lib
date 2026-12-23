# Principal transfer for a real spin Abel pair of rank two

For any real spin cover of rank two, `IsAbelPair.principal_two` proves
that an Abel pair \(f,u\) satisfies
\[
 u(\sigma(x))=\operatorname{halfTransfer}(f,x)
\]
whenever the determinant is positive and the normalized trace is greater
than \(-2\). Here \(\sigma\) is any principal polar section normalized
at the identity.

The auxiliary `normalizedEntryTwo` converts the entry coordinates of
`IsAbelPair` to the normalized triangles of `KPArchRadial`. At positive
diagonal entries \(a,b\) the free entry becomes \(w\sqrt{ab}\). There
is exactly one strictly upper entry, so evaluation at this entry preserves
product Lebesgue measure. Rescaling then contributes \(\sqrt{ab}\) in
`integral_entry_two`. For the squared diagonal the corresponding factor
is \(ab\). Since the linear side also carries `detFactor` equal to
\(\sqrt{ab}\), the factors cancel.

The positive triangular subgroup lies in the principal polar domain.
Its coordinates are contractible, so the triangular lift coincides with
the polar section there by uniqueness of continuous lifts. This gives
`IsAbelPair.normalized_two`, the equality of normalized triangle integrals.
The factorization in `KPTraceSpinRadialPart` and the coefficient formula
in `KPTraceSpinHalfAngle` express \(u\) on the principal section as a
spherical function times `spinHalfAngle`. The result follows by the
profile comparison of `KPTraceSpinProfile`.
