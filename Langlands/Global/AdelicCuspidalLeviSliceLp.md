# Integrability of cuspidal Levi slices

`AdelicCuspidalLeviSliceLpStatement` concerns a continuous adelically smooth
function \(f\) that is left invariant under the parabolic quotient subgroup and
cuspidal along a standard parabolic. Assume bounds for all its archimedean
derivatives with a common nonnegative exponent in the height of a
positive-dimensional matrix representation. For each adelic point \(g\), the
slice \(m\mapsto f(j(m)g)\), with \(j\) the Levi inclusion, belongs to every
\(L^p\) on the norm-one rational Levi quotient.

The proof pulls back the open finite level of \(f\) by the Levi inclusion
conjugated by the finite component of \(g^{-1}\). Smoothness on the infinite
fibres follows by composition. The chain rule takes each letter of a Levi
derivative word to the derivative at the identity of
\(t\mapsto g_\infty^{-1}j_\infty(t)g_\infty\). The restricted representation
computes the ambient height of \(j(m)\), and submultiplicativity of the ambient
height absorbs the fixed right translate \(g\) into the bound. The resulting
Levi estimates have the original exponent.

`leviFibreCuspidality` makes each translated Levi slice cuspidal.
`adelicNormOneCuspidalRapidDecay` at decay exponent zero bounds the slice on
norm-one representatives, and `memLp_normOneRationalRestriction` uses rational
invariance and finiteness of the quotient measure to give the \(L^p\) result.
