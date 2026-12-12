# The coefficient action and the prime Tate module at a fixed point

Let \(s\) be an algebraically closed field-valued point of the represented
CM level, fixed under precomposition by a field automorphism \(\sigma\).
Use the polarized abelian scheme and invariant frame orbit at the
component through which \(s\) factors. The loop \(\gamma\) on the fibre
functor at that point precomposes lifts with \(\sigma\).

`cmHarrisCoefficientPointTateIntertwiner` supplies a local similitude \(a\)
at the rational coefficient place \(p\). In the prime component of the
adelic frame, inverse Tate monodromy by \(\gamma^{-1}\) is right
multiplication by the underlying unit of \(a\). On the inverse limit of
the coefficient sections, after scalar extension to \(K_\lambda\), the
operator given by pullback along \(\sigma\) intertwines with the algebraic
representation evaluated at \(a\) over \(K_\lambda\).

The frame comparison at the fixed point supplies a single coarse
monodromy element \(g\) and an equivalence carrying the pullback operator
to the action of its classes on the coefficient diagram. Composing with
the completed lattice equivalence gives the action on
\(K_\lambda\otimes_K W\). Here \(a\) is the local component of the inverse
of \(g\) after passage from the opposite group. The inverse prime Tate
action formula identifies this same element in the abelian scheme's
rational Tate module.

`cmHarrisCoefficientPointKernelSimilitude` treats the case where point pullback
is the identity on the coefficient section diagram. The limit functor and scalar
extension preserve the identity, and the intertwining equivalence is surjective.
Thus the similitude giving inverse Tate monodromy belongs to the kernel of the
coefficient representation over \(K_\lambda\).
