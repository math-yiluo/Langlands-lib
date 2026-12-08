# Bounds for the complex Iwasawa extension

The scalar multiplier of the Iwasawa extension is the polarized Gram
expression with constant polynomial \(1\), evaluated at \((g,\bar g)\).
The Gram determinant at each trailing index is the corresponding principal
minor of \(gg^*\). For a lower-unipotent \(g\), Cauchy–Binet expresses it as
a sum of squared minor norms containing the diagonal minor, whose norm is
one. Bounding the entries and determinant of the padded Gram matrix gives
an upper bound polynomial in \(1+\|g-I\|\), with the matrix operator norm.
The lower bound of one also controls the inverses of the Gram determinants,
so any fixed complex exponents give a multiplier with polynomial growth.

The Gram expression with polynomial \(1\) and those with coordinate
polynomials at zero exponents give smoothness of the multiplier and the
unitary factor near \(I\). Both take their identity values there. For a
compact profile \(\psi\) of Lipschitz constant \(L\), the local Lipschitz
bounds control the variation of the extension by a constant times
\((\|\psi\|_\infty+L)\|g-I\|\). Outside a fixed ball around \(I\), the
multiplier growth bound and the supremum norm of the profile give
\[
  \bigl|\operatorname{extension}(s,\psi)(g)-\psi(I)\bigr|
    \le C(\|\psi\|_\infty+L)\,\|g-I\|(1+\|g-I\|)^p .
\]
The constants \(C\) and \(p\) are independent of the profile.

The estimate implements the Iwasawa-coordinate step of the compact Dirac
construction in Bernstein–Krötz, *Smooth Fréchet globalizations of
Harish-Chandra modules*, §12.1.4.
