# Regular weighted Howe finiteness

`RegularHoweStatement` treats the regular part of Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques*
(1995), IV.1, p. 54. The compactness condition is in the fixed Levi
algebra \(\mathfrak m\). The family \(X_i\) lies in the \(M(F)\)-saturation
of one compact subset of \(\mathfrak m(F)\).

Take a nonarchimedean local field of characteristic zero and a family of
ambient groups \(G_j\) with Arthur heights for \(M\) in each \(G_j\).
The height data use a common real inner product space and subspace \(a\)
with root sets \(R_j\). `leviPoint` is the image \(X_{j,i}\) of \(X_i\)
under the differential of the base Levi inclusion. It must be regular in
\(G_j\) with full rational stabilizer contained in the image of \(M\).

Assume closure under proper faces. For each proper face \(Q\) at \(j\)
there is an index \(k\) with parabolic coordinates for \(G_k\) in
\(G_j\), with \(R_k\) equal to the Levi roots of \(Q\). `atRoots` just
transports heights along this equality. The charts and projections must
satisfy `RefinesFace`. For each \(i\), the representatives and measures
must satisfy `CompatibleFaceOrbit`, including the Iwasawa normalization and
compatibility of the stabilizer measures under inclusion.

For every \(j\) the maps
\[
 f\longmapsto J_M^{G_j}(X_{j,i},f)
\]
are complex linear. Their restrictions to the tests invariant by any
fixed open additive subgroup of \(\mathfrak g_j(F)\) span a
finite-dimensional space. This is `HoweFinite`, the image assertion of
IV.1 written using the generators of the free vector space. The formulation
allows all open groups of periods, since finiteness on tests invariant by
a smaller group implies finiteness on tests invariant by a larger one.

The statement uses the explicit regular orbital integrals of III.1,
p. 48, and the system of compatible parabolics required for the induction
of IV.5, p. 59. It leaves the construction of that system and the singular
case of III.2 outside its scope.
