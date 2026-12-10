# The minimal pair on the Levi of a refined parabolic

Given a minimal refinement \(S\) of \(P\), `ParabolicPair.zeroLeviRefinement`
constructs a parabolic pair on the zero Levi of \(P\). Its split part is
\(\mathfrak a_S \cap \ker(\mathrm{pr}_{\mathfrak a_P})\), using the projection
for the involution trace form. Its regular element is the component of the
regular element of \(S\) in this subspace.

Every vector of \(\mathfrak a_S\) is the sum of its projection and a vector in
the Levi split part. Vectors in the Lie algebra of the zero Levi commute
with the projection. Thus commutation with the projected regular element
implies commutation with the regular element of \(S\). Likewise a
self-adjoint vector in the Levi commuting with the Levi split part commutes
with all of \(\mathfrak a_S\); maximality in the ambient group puts it in
\(\mathfrak a_S\) and the Levi trace condition puts it in the complement.

This split decomposition is the restricted-root geometry for normalized
induction in stages, as used in Bernstein–Krötz, §11.3, proof of Theorem 11.5.
