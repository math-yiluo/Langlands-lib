# Inflation from a finite Galois splitting field of a torus

`Langlands.Endoscopy.LocalDuality.torusSplitting` proves
`TorusSplittingStatement` from `Langlands.Endoscopy.LocalDuality.Splitting`.
Let \(E/F\) be a finite Galois extension splitting the torus \(T\), and
let \(K/F\) be a separable closure containing \(E\). Write
\(p\colon\Gamma=\operatorname{Gal}(K/F)\to\Delta=\operatorname{Gal}(E/F)\)
for restriction and \(N=\ker p\). The proof works in every characteristic.

## The coefficient map and the kernel

The coefficient map \(f\) sends a tensor in
\(A=E^\times\otimes X_*(T_E)\) to its evaluation in \(T(E)\) extended to
\(B=T(K)\). The underlying equivalence `coefficientPointEquiv` identifies
\(A\) with \(T(E)\). Equivariance follows from `tensorPointIso` and
`GaloisPoint.relativeExtend_conjugate`. Extension of points is injective
by affineness. A point fixed by \(N\) is fixed by every automorphism over
\(E\), so `GaloisPoint.relativeAlgebraicDescend` recovers its \(E\)-point.
Thus \(f\) identifies \(A\) with \(B^N\).

The proof of `restriction` uses `coefficientBaseChangeEquiv` to read a
locally constant cocycle restricted to \(\operatorname{Gal}(K/E)\) as a
cocycle on \(T_E(K)\). The inclusion of Galois groups is continuous by
`BrauerComparison.krullRestrictScalars`. The restricted cocycle takes
value one at the identity, so the Krull neighbourhood basis gives a
finite intermediate field over \(E\) whose fixing subgroup lies in the
fibre of one. `GroupScheme.TorusH1.split_coboundary_of_finite` recovers a
finite Galois cocycle and applies Hilbert 90 in split coordinates.
Transport back along the point equivalence and `towerRestrictionKernelEquiv`
gives \(b\in B\) with \(c(\sigma)=b^{-1}\sigma(b)\) for \(\sigma\in N\).

## Descent and comparison of classes

The private lemmas in `Splitting` use these properties of \(p\) and \(f\)
to compare the two cohomology models. A tensor cocycle \(z\) gives the
multiplicative cocycle \(\sigma\mapsto f(z(p\sigma))\). This is locally
constant because `BrauerComparison.normalKrullRestriction` is continuous
and \(\Delta\) is discrete.

For injectivity and independence of representatives, `same_class` uses
`groupCohomology.H1π_eq_iff`. The additive equation \(y-x=d a\) becomes
\[
 f(y(p\sigma))=f(a)^{-1} f(x(p\sigma))\,\sigma(f(a)).
\]
Conversely, a point relating the inflated cocycles is fixed by \(N\),
since both cocycles are one there. The point is therefore \(f(a)\) for
some \(a\). Injectivity of \(f\) and surjectivity of \(p\) recover the
additive equation on \(\Delta\).

For surjectivity, `represent` takes a locally constant representative
\(c\) and replaces it by \(d(\sigma)=b c(\sigma)\sigma(b)^{-1}\) using the
point from `restriction`. This cocycle is one on \(N\). In `descend`, the
cocycle identity applied to \(\tau(\tau^{-1}\sigma)\) gives
\(d(\sigma)=d(\tau)\) whenever \(p\sigma=p\tau\). Applying the identity
to \(n\sigma\) for \(n\in N\) then shows that each value belongs to
\(B^N\). Choosing lifts along \(p\) and preimages along \(f\) gives a
function on \(\Delta\) whose cocycle law follows by applying \(f\).
Its inflation is exactly \(d\), which represents the original class.

Finally `comparison` chooses representatives using the surjectivity of
`H1π`. The equality criterion makes this choice immaterial. Pointwise
addition of tensor cocycles corresponds to pointwise multiplication in
`LocallyConstantH1`. Since every finite class has a representative, the
formula required by `IsSplittingMap` determines the group isomorphism
uniquely.
