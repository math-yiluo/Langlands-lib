# Torus coordinate operators from Hecke words and rotation

Let \(b\in\mathbb C^\times\), \(q=b^2\), and \(z=(z_0,\ldots,z_m)\)
be the inducing parameters. Write \(T_i\) for the left simple
coordinate operator at the adjacent transposition \(s_i=(i,i+1)\),
and let \(C_z\) be the basic rotation coordinate operator.
For \(r\in\{0,\ldots,m\}\) put
\[
 P_r=T_0 T_1\cdots T_{r-1},\qquad
 Q_r=T_{m-1} T_{m-2}\cdots T_r,\qquad
 X_r(z)=b^{m-2r}Q_r^{-1} C_z P_r .
\]
The inverse in the word is implemented by reversing the factors
and replacing \(T_i\) by \(q^{-1}(T_i-(q-1)\mathrm{id})\).
The simple quadratic identity proves the cancellation of these words.

Let \(\delta_w\) be the function supported at \(w\) with value one.
If \(p_r=s_0\cdots s_{r-1}\), then \(P_r\delta_1=\delta_{p_r}\)
and \(Q_r\delta_1=\delta_{\tau^{-1}p_r}\) for the cyclic successor
\(\tau\). The proof appends one simple factor at a time, using
commutation of the left and right formulas and the right ascent
action on coordinate vectors. The permutation \(p_r\) sends \(r\)
to zero, so the rotation sends \(\delta_{p_r}\) to
\(b^{2r-m}z_r\delta_{\tau^{-1}p_r}\). The inverse word cancels \(Q_r\)
and leaves \(X_r(z)\delta_1=z_r\delta_1\).

`torusCoordinate_mul_normalizedSimple` proves the covariance of
these operators with a rational simple intertwiner \(R_s(a)\).
The finite words commute with \(R_s(a)\), and the rotation covariance
gives \(X_r(z\circ s)R_s(a)=R_s(a)X_r(z)\).

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, IV.1, the rotation
(printed p. 862), V.2, torus and simple generators (printed pp. 866–867),
and V.4, specialization by the inducing parameters (printed pp. 868–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
