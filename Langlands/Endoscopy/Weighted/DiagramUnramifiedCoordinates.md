# Cocharacter maps of the unramified diagram

`DiagramUnramifiedCoordinatesStatement` connects the rational quotient
of an [unramified diagram](DiagramUnramified.md) with the inverse of the
fixed-to-quotient arrow of Waldspurger, *A propos du lemme fondamental
pondéré tordu*, §5.3, p. 151. The relevant conjugations are those of
*L’endoscopie tordue n’est pas si tordue*, manuscript §3.2, p. 26, and
§5.9(ii), pp. 69–70.

All cocharacters are geometric. In `DiagramReferenceCoordinates`, choose
identifications of \(A.Y,A'.Y\) with the cocharacters of the reference
tori \(T,U\). The action on \(A.Y\) is `diagramTwist`, the inverse of
the coweight map, and must agree with pushforward by the reference
automorphism. No equivariance of the two identifications for the pinned
Galois actions is imposed.

Write \(W=T^\natural\), \(S=T_0\), \(B=T^\flat\), \(w:W\to S\) and
\(q:S\to B\) for the tori and maps of the diagram. The three maps in
reference coordinates are

* `projection` \(p:A.Y\to A'.Y\) induced by \(\xi\),
* `fixed` \(i:X_*(W)\to A.Y\) induced by \(w\) followed by
  conjugation by \(g_0\),
* `endoscopic` \(e:X_*(B)\to A'.Y\) induced by conjugation by \(h\).

`Comparison` requires that \(i\) identify its source with the fixed
lattice, that \(e\) be bijective and that \(pi=e(qw)_*\). The fixed
lattice assertion reflects connectedness of the multiplicative group,
and the square follows from the conjugation formula defining \(q\).
The geometric quotient gives `DiagramTorusQuotient` for \(p\) at a
common period \(n\) prime to the residue characteristic.

The same period enters the [norm inverse](DiagramFixedIsogeny.md).
For every characteristic-zero field \(k\) there is a linear section \(j\)
of \(p\) after extension to \(k\), with image in the fixed subspace.
If \(r:B\to W\) is the integral norm factor, the normalization is
\[
  n j(1\otimes e(y))=1\otimes i(r_*y).
\]
Indeed the right side lies in the fixed subspace and projects to
\(n\otimes e(y)\) by the square and the power identity. This describes
the inverse on the full torus before its decomposition into summands.
