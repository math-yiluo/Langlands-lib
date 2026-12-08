# Truncation of the simple spherical integral

Let \(a=z_i/z_j\) for adjacent positions \(i<j\), let \(q\) be the
residue cardinality, and let \(M\) be the additive Haar mass of the
integer ring. Write \(F_s(c)\) for the spherical section evaluated at
\(\dot s^{-1}n_{ij}(c)\). On the integer ring \(F_s\) has value one.
On the annulus of elements of order \(-k\), for \(k>0\), it has value
\((q^{-1}a)^k\) by the rank-one Iwasawa exponent formula. The annulus has
mass \(M(q^k-q^{k-1})\), so its contribution is \(M(1-q^{-1})a^k\).

Adding these contributions gives the finite identity for \(n\ge 0\)
\[
(1-a)\int_{\varpi^{-n}\mathcal O} F_s(c)\,dc
  +M(1-q^{-1})a^{n+1}=M(1-q^{-1}a).
\]
The Lean proof starts with the integral on the integer ring and adds one
annulus at a time. This gives the spherical numerator at all parameter
values, including \(a=1\).

The identity supplies the spherical term in a finite truncation of the
simple intertwiner for Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires, un lemme fondamental*, V.4, specialization
of the intertwining operators, printed pp. 869–870.
