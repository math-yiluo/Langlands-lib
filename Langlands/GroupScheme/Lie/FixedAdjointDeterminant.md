# Trivial adjoint determinant from a fixed Lie algebra

Let \(G\) be a connected reductive group over a field \(k\) of characteristic
zero and \(a\) an automorphism of \(G\). Let \(H\) be a smooth connected
affine group of finite type with a homomorphism \(i:H\to G\) that is monic
on the underlying objects over \(k\). Suppose that the image of \(di\)
is precisely the fixed space of \(da\). The theorem
`adjointDeterminant_eq_zero_of_fixed` proves that the rational character
\(\det(\operatorname{Ad}_H)\) is trivial, written as zero in the additive
character group.

## From the tangent image to the adjoint trace

Functoriality of the dual-number tangent Lie algebra makes \(da\) a Lie
automorphism, with inverse the differential of the inverse of \(a\).
The differential of \(i\) is injective by monicity. By
`hasCentralRadical_of_isConnectedReductive` the radical of the ambient
Lie algebra is central. Thus `Langlands.Algebra.FixedTrace.trace_fixed`
identifies the trace of \(\operatorname{ad}_H(y)\) with that of
\(\operatorname{ad}_G(di(y))\). The latter is zero by
`trace_toEnd_eq_zero_of_isConnectedReductive` in `Rational.LeviRadicalTrace`.

## From the trace to the character

The calculation in `comp_adjointDeterminant_eq_one` uses the same
first-order determinant formula as `Rational.LeviRadicalTrace`, now to
recover the value of the character from the trace. For a tangent point
\(g=1+\varepsilon y\) over \(k[\varepsilon]/(\varepsilon^2)\), naturality
of the matrix of the conjugation action shows that its reduction is the
identity matrix. The dual-number determinant formula gives

\[
 \det(\operatorname{Ad}_H(g))
   =1+\varepsilon\operatorname{tr}(\operatorname{ad}_H(y)).
\]

Here `coordinateMatrix_conjugation_snd` identifies the coefficient of
\(\varepsilon\) in the matrix, and `trace_toEnd_eq_trace_kernelDifferential`
identifies its trace. The determinant is the value of the rational character
by `adjointDeterminantCharacter_affinePoints` and `coordinateMatrix_det`.

If all these traces vanish, every tangent point belongs to the scheme
kernel of the character. This kernel is a closed subgroup of an affine
group of finite type, hence affine of finite type and smooth by Cartier's
theorem in characteristic zero. As \(H\) is smooth and connected, the
full tangent image implies that the kernel equals \(H\) as a subgroup
functor, by `RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top`.
Evaluation on the identity morphism of \(H\) gives triviality of the
character itself. This proves `adjointDeterminant_eq_zero_of_trace` and
completes the argument for a fixed tangent image.
