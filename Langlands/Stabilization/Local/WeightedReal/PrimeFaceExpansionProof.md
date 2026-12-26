# Deriving the face expansion from the splitting formula

`primeFaceExpansion` proves `PrimeFaceExpansionStatement`, the simultaneous
version of Arthur (2005), §17, (17.9). The proof uses the splitting formula
for a product of families. It also tracks the exceptional spectral
hyperplanes in the original space, including those introduced by passing
to smaller Levi spaces.

## Isolating a chamber

First take a chamber \(Q\) in a Levi space \(b\). Put \(c_Q=\theta_Q\)
and \(c_S=0\) at all other chambers. Each component is smooth. At an
adjacent wall both components vanish because the two opposite normals occur
among the respective simple roots. Thus \(c\) is a family. Wherever
\(\theta_Q\ne 0\), the weighted sum for \(cd\) is exactly \(d_Q\).
In the splitting formula, write each coefficient \(c_M^K\) as the sum over
chambers extending \(K\). Only \(K\subseteq Q\) contributes, and then
only the chamber \(Q\) contributes. The coefficient is
\(\theta_Q/\theta_Q^K\), with the denominator computed in the root system
of the Levi of \(K\). Projection to the face space of \(K\) leaves
\(d'_K\) unchanged since every term in it uses only this space and its
subspaces. This proves the chamber identity on the common regular locus.

## Restriction and exceptional sets

For a face \(Q\) of the original space \(a\), take \(b\) to be its face
space. This is a Levi space and \(Q\) is a chamber there. A subface
\(K\subseteq Q\) has its face space inside \(b\). Consequently the
subfaces of \(Q\) and all their face spaces agree in both descriptions.
Extending chambers first to \(b\) and then to \(a\), and using the family
identity for extensions, identifies all restricted values. Nested
orthogonal projections then identify the prime sums term by term.

For independent vectors, the Gram volume is positive and the Gram dual is
independent, as seen by pairing any linear relation with each original
vector. Applied to the simple roots of each relevant Levi chamber, this
shows that both ordinary and dual denominators are nonzero off finitely
many hyperplanes with nonzero normals. Include those normals and the
exceptional vectors from splitting, mapping them into \(a\) by the
subspace inclusions. A finite union over the faces works simultaneously.
