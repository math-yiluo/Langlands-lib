# Lowering at negative weights

Let \(H\) be a complex linear endomorphism. It has locally finite
negative spectrum if every vector lies in a finite-dimensional
\(H\)-invariant subspace and every eigenvalue of \(H\) has strictly
negative real part.

In a representation of an \(\mathfrak{sl}_2\) triple \((H,E,F)\)
with this spectrum, the lowering operator \(F\) is injective.
Its kernel is \(H\)-stable, so a nonzero vector in the kernel
would yield an \(H\)-eigenvector \(v\) there by local finiteness.
Successive powers of \(E\) raise the weight of \(v\) by two
and must eventually kill it. If \(E^n v\) is the last
nonzero vector, the lowering identity on \(E^{n+1}v\) gives
weight \(-n\) for \(v\). The weight of \(E^n v\) would then be
\(n\), contradicting negativity.

This is the lowering-operator argument used for the semisimple
Laplacian in Wallach, *Real Reductive Groups I*, §§8.3.7–8.3.8.
