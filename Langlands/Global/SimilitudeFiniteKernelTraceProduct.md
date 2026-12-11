# Normalizing finite adelic kernel Haar on order cylinders

The base cylinder is the intersection of the finite adelic kernel with the
adelic level of a full order. Its compactness and openness make it a
positive compact set. The definition `finiteKernelOrderHaar` uses Mathlib's
Haar measure assigning mass one to this positive compact set, then multiplies
by the prescribed base mass. A positive finite scalar gives a Haar measure,
and its value on the base cylinder is exactly the prescribed mass.

Fix a finite set \(S\) of places. Let \(\nu_v\) be a local Haar measure on the
kernel and \(J_v\) its order subgroup. Set the base mass to
\(\prod_{v\in S}\nu_v(J_v)\). This product is positive and finite by
compactness, openness and the presence of the identity in each \(J_v\).
For a family of open subgroups \(U_v\) with \(U_v=J_v\) away from \(S\),
`measure_finiteKernelOrderHaar_cylinder` gives the mass of its adelic kernel
cylinder as \(\prod_{v\in S}\nu_v(U_v)\). The proof applies the relative
cylinder formula from `SimilitudeFiniteKernelCylinders` and cancels the
positive finite product of the order masses.
