# Interpolation on a subset of relative characters

This is a one-sided version of the regular Fourier calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9 pp. 91–92 and I.4.11(i)–I.4.12 pp. 95–101. It uses the neutral centralizer convention of the measured matching rows from I.2.4 pp. 34–35. The argument applies to a finite selection of rows, potentially fewer than the number of rational classes.

Fix a regular source point \(p\) and an anchor row \(b\) through it. Write \(q_i\) for the chosen rational representatives of the matching locus of \(b\). In `LocalFamily.RowAt`, `column` identifies their indices with the group of rational classes by composing the equivalence with the class kernel and its realization as a subgroup. Write \(c_i\) for the resulting group elements. The two nonzero scalars in the matching formula are

\[
 s_r=\operatorname{twistRoot}_r\,\Delta_r(p),
 \qquad
 w_i=\frac{\Delta_b(q_i)}{\Delta_b(p)}\,[Z_{\mathrm{full}}(q_i)(F):Z_{\mathrm{neutral}}(q_i)(F)]^{-1}.
\]

Here `scale` uses the determinant factor of the particular row, and `weight` uses the source index at the individual representative. For a row \(r\) through \(p\) with relative label \(\chi\) against \(b\), `RelativeLabel.coefficient` evaluates the ratio of the normalized factors on the class of \(q_i\). Consistency makes the representative sets agree. Expanding the finitely supported linear combination in `RelativeLabel.sum` gives

\[
  \operatorname{row}_r(f)=s_r\sum_i \chi(c_i)w_i I(q_i,f).
\]

`interpolate` assumes characteristic zero, a finite family \(r_j\) with injective relative labels \(\chi_j\) against the same anchor, and an open set containing every \(q_i\). For arbitrary values \(v_j\), prescribe the normalized source orbital values

\[
 I(q_i,f)=w_i^{-1}\sum_j\chi_j(c_i)^{-1}\frac{v_j}{s_{r_j}n},
 \qquad n=\#\{i\}.
\]

The class of the identity gives \(n>0\). The matching theorem at the anchor gives triviality of the source character on the full centralizers. Properness of the semisimple orbits, separation and nonvanishing of the discriminants allow orbital interpolation with support in the specified open set. Interchanging the finite sums leaves only the diagonal terms. For unequal characters the character sum vanishes by permuting the representatives by a translation at which the characters differ.

This proves existence with the specified row values. It does not require that every character occur and makes no uniqueness claim.
