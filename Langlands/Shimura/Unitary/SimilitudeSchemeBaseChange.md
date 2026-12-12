# Base change of the affine similitude group scheme

Let \(A\) be a finite free \(R\)-algebra with an \(R\)-linear anti-involution
\(\sigma\). For any commutative \(R\)-algebra \(S\), `baseChangeIso` identifies
the pullback of its affine similitude scheme to \(\operatorname{Spec} S\)
with the similitude scheme of \(S \otimes_R A\), using the extended involution
and basis.

On a test scheme \(T\) over \(S\), the pullback adjunction expresses a point
as a similitude over the restricted global-sections algebra
\(\Gamma(T,\mathcal O_T)\). The tensor-tower comparison
`baseChangeTowerSimilitudes` sends the underlying unit through the canonical
tensor isomorphism and preserves its multiplier. Its naturality gives the
scheme isomorphism through the functor of points.
