# Extending a dual homomorphism by two sections

For the standard maps in `Realization.QuasiSplitAuxiliary.Attached.Hom`,
one needs a map of Weil forms carrying a specified splitting section
to another. The construction here is the elementary semidirect product
calculation in the coordinates of `MatrixLGroup`. It applies to arbitrary
homomorphic sections and any change of the base group \(q:W\to\Gamma\).

`SectionMap A B s t` consists of a homomorphism \(i\) of the dual
groups, membership of the graphs of \(s,t\) in the respective matrix
groups and the intertwining identity
\[
  i(s(\sigma)y s(\sigma)^{-1})=t(\sigma)i(y)t(\sigma)^{-1}.
\]
For \(x=(g,w)\) in the first pullback, `part` is
\(h=g s(qw)^{-1}\). Membership in the dual group follows by multiplying
the element over \(qw\) by the inverse of the section there. The
factorization `factor` writes \(x=(h,1)(s(qw),w)\).

`extend` sends \(x\) to \((i(h)t(qw),w)\). For a product \(xx'\),
its dual factor is the product of \(h\) with the conjugate of \(h'\)
by \(s(qw)\). Applying the intertwining identity gives multiplicativity.
The resulting map has the prescribed restrictions to the dual group
and the section. These determine it uniquely by `factor`. Equality
of images first gives equality of the Weil coordinates, then equality
of the dual factors when \(i\) is injective. The formula proves
continuity when \(q,s,t,i\) are continuous.

`restriction` applies this construction to `CentralDualProjection`.
Suppose the two projections are trivial on the respective sections over
\(W\) and agree on the dual group after pullback by the kernel map.
The cocycle law on the two factors of `factor` gives a product on each
side. The section contributes the identity on each side because the
action preserves it. The products then agree pointwise by definition.
This proves compatibility on the entire Weil form. Existence of
the sections and the equivariant dual homomorphism is separate.
