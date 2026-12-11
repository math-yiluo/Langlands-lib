# Normalization of an affine ray through a standard face

A point \(H_0\) in the closed minimal positive chamber determines a standard
face. `ParabolicPair.chamberPointRho` identifies the minimal half-sum of roots
restricted to the split space of that face with the half-sum for the
chamber-point parabolic.

On the nilradical of the chamber-point parabolic, the proof computes the trace
of the commutator with a face split vector in two decompositions. The
decomposition into root spaces of the chamber-point parabolic gives twice its
half-sum. The decomposition into minimal root spaces with positive value at
\(H_0\) gives twice the restricted minimal half-sum, because minimal roots of
value zero at \(H_0\) vanish on the face split space.

`ParabolicPair.eventually_chamberPoint_affineRay` shows that an affine ray with
direction in the open face chamber eventually belongs to the open minimal
chamber when the base point is strictly positive on the minimal positive roots
that vanish at \(H_0\). Roots with positive value at \(H_0\) grow with positive
slope on the ray. The other roots keep their positive value at the base point.

These are the root-sum and chamber facts used when regrouping normalized
coefficient expansions by restriction of exponents in Langlands, *On the
Classification of Irreducible Representations of Real Algebraic Groups* (1973),
Section 4, pp. 65–66.
