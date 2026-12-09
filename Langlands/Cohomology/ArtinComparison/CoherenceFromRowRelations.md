# Coherence from local generation of relations

`HasLocallyGeneratedRowRelations` is a condition on a sheaf of commutative
rings \(\mathcal O\) on a topological space in universe zero. Given a finite
row \(f\) of sections on an open \(U\) and a point of \(U\), it asks for a
neighborhood \(V\subseteq U\) with finitely many rows \(r_\ell\) satisfying
\(\sum_j f_j|_V r_{\ell j}=0\). Every row of coefficients giving a relation
on an open \(W\subseteq V\) must, near each point of \(W\), be a linear
combination of the restricted \(r_\ell\).

`isCoherent_unit_of_hasLocallyGeneratedRowRelations` proves that this condition
implies coherence of \(\mathcal O\) as a module over itself. The criterion
expresses the finite-type kernel clause of coherence in terms of coefficients.
The identity section already generates the unit module.

On the slice site over \(U\), a morphism from a finite free module to the
unit module is determined by the row of images of the basis sections over
\(U\). Its kernel is computed on sections. On a neighborhood \(V\) furnished
by the condition, lift each relation row to a section of that kernel. Any
kernel section over \(W\subseteq V\) has a row of coefficients that is a
relation on \(W\). After restricting further about a point of \(W\), the
given linear combination of the relation rows yields the same kernel
section because the kernel inclusion is injective on sections. This proves
local surjectivity of the map from the free module on the chosen generators.
The resulting epimorphism gives finite generation on \(V\). These
neighborhoods cover \(U\), so finite type of the kernel follows by locality.
