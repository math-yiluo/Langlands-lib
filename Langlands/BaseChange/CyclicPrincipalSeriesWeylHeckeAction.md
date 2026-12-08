# Simple Hecke action in the sign-normalized Weyl eigenbasis

Take \(b\in\mathbb C^\times\) and \(q=b^2\) with \(q\ne 1,-1\).
Let \(e_w\) be the joint torus eigenbasis at pairwise distinct
parameters \(z_i\in\mathbb C^\times\) with \(z_i\ne qz_j\) for \(i<j\).
For \(s=(i,j)\) adjacent, put \(u=z_{w^{-1}i}\) and \(v=z_{w^{-1}j}\).
The matrix of the left simple coordinate operator sends \(e_w\) to
\[
 d(w)e_{sw}+(d(w)-1)e_w,\qquad d(w)=\frac{u-qv}{u-v}.
\]
The theorem `toMatrix_leftSimple_weylEigenbasis` identifies this
matrix with `simpleGenerator`. At the residue cardinality the
left coordinate operator comes from the actual integrated normalized
simple double-coset operator.

Let \(a=v/u\). When \(1-qa\ne 0\), the simple rational operator
with source ratio \(a\) sends the identity coordinate vector to a
combination of the identity vector and the vector supported at \(s\).
The Weyl intertwiner for \(w\) sends the former to \(e_w\) and the
latter to \(T_s^L e_w\), by finite covariance. The product of the
two intertwiners sends the identity vector to \(e_{sw}\), by the
joint eigenvalues and the sign evaluation. This gives
\((1-a)T_s^L e_w+(q-1)a e_w=(1-qa)e_{sw}\).

When \(1-qa=0\), the ordered denominator assumption forces
\(w^{-1}j<w^{-1}i\). Use the Weyl intertwiner for \(sw\) and precede
it by the simple operator at source ratio \(q\), which is defined
for \(q\ne1,-1\). Its image has right simple eigenvalue minus one.
The left and right formulas agree on the identity coordinate vector,
and the left operator commutes with both intertwiners. Consequently
\(T_s^L e_w=-e_w\), which is the formula with \(d(w)=0\).

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.3(2)
(printed p. 868) and V.4, specialization and normalization
(printed pp. 868–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
