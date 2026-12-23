# The upper projection for the even orthogonal Lie algebra

This is the algebraic part of the ordinary Whittaker lattice
construction for the generic packet comparison in AGIKMS, Appendices
D.1 and D.3. It uses the rational form and trace normalization of
`EvenShiftStatement`.

Let \(Y\) be the Lie algebra of the even special orthogonal group in
size \(2m+2\) over a field of characteristic zero and let
\(\beta(z,y)=c\operatorname{tr}(zy)\) for \(c\ne0\).
`EvenProjectionStatement` supplies the normalized regular point
\(x=S/2\), the bracket \(b(z,y)=[z,y]\), the operator \(D=[x,-]\)
and the projection \(q\) keeping the entries whose row level is
strictly less than their column level. In particular, the entire
middle square is discarded.

The functional \(\beta(x,-)\) is \(c\) times the sum of adjacent
entries through the first middle axis. The alternating form
\(\omega(z,y)=\beta(Dz,y)=\beta(x,[z,y])\) satisfies
\[
 \omega(qz,y)=\omega(z,y-qy).
\]
The kernel of \(D\) lies in the kernel of \(q\), and
\(\beta(x,-)\) vanishes on the latter.
