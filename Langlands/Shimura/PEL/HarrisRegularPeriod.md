# Regular polarized periods and finite frames for the Harris datum

Throughout, \(A\) is finite-dimensional over \(\mathbb{Q}\) and
\(B=\mathbb{R}\otimes_{\mathbb{Q}}A\). Let \(\psi\) be the real scalar
extension of the reference trace form and \(\sigma\) the involution of
\(A\). For a unit \(s\) of \(A\), the twisted form is
\(\psi_s(x,y)=\psi(xs,y)\).

`HarrisRegularHodge` records complex-action conditions on \(B\) for an
arbitrary unit \(s\). It consists of an \(\mathbb{R}\)-algebra
homomorphism \(H:\mathbb{C}\to B\) with three properties:

- right multiplication by \(H(i)\) preserves \(\psi_s\);
- \(\psi_s(x,xH(i))>0\) for every nonzero \(x\);
- for every \(a\in A\), the characteristic polynomial of left
  multiplication by \(1\otimes1\otimes a\) on the summand of
  \(\mathbb{C}\otimes_{\mathbb{R}}B\) where \(\mathbb{C}\) acts through
  \(H\) by its own scalars (Kottwitz's \(V_1\)) equals the same
  polynomial for the reference complex structure \(h_0\).

This structure does not require \(s\) to be symmetric, so it does not
by itself say that \(\psi_s\) is alternating. Symmetry
\(\sigma(s)=s\) is an explicit hypothesis of
`HarrisRealHodgeComparisonStatement`. For each symmetric \(s\) and each
such \(H\), that statement asserts a unit \(x\) of \(B\) with
\(s=x\,\sigma(x)\) in \(B\) and \(H(i)\,x=x\,h_0(i)\). Right
multiplication by \(x\) is then a real isometry from \(\psi_s\) to
\(\psi\) that intertwines the two complex structures.

A `HarrisRegularPeriod` consists of a `LocallyStandardRegularForm`,
whose unit \(s\) is symmetric and has the prescribed real and finite
local factorizations, together with a `HarrisRegularHodge` for \(s\)
and a finite-adelic frame unit \(g\). The frame equation is
\(g\,s\,\sigma(g)=c\) for some unit \(c\) of the rational finite adeles.
At a finite level \(K\), two periods are equivalent when a rational
unit \(g\), a positive rational \(c\) and an element \(b\) of \(K\)
satisfy \(g\,s\,\sigma(g)=s'c\), conjugate the complex structure by
\(g\), and change the frame to \(b\,f\,g^{-1}\).

The transporter with ordinary group element \(a\) multiplies the frame
unit on the left by \(a^{-1}\). Inverse frame coordinates therefore
undergo the ordinary right translation by \(a\). The finite-level
conjugation condition of the transporter makes this map descend to
period classes.

The regular PEL data and the real comparison follow R. E. Kottwitz,
*Points on some Shimura varieties over finite fields* (1992), §4,
Lemma 4.2, printed pp. 387–388, and §8, printed pp. 398–400. Lemma 4.2
concerns nondegenerate alternating forms with the prescribed adjoint,
which is why the comparison assumes a symmetric twist unit. The
finite-adelic level orbits of frames, their precomposition, and the
right translation action are those of M. Harris and R. Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
§III.1, printed pp. 91–92.
