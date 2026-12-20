# Residual transfer for a connected parameter representative

`Langlands.Endoscopy.Tempered.ConnectedResidualSlotStatement` treats
the identity action on the residual group. It uses the conventions
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv
2410.13504v3, §1.6 and Remark 1.6.2, pp. 22–23, Lemma 6.3.1,
pp. 106–107, and §D.2, pp. 181–182.

Let \(x\) be the positive-degree tempered residual row of a proper
Levi, presented with a signed pairing and zero Arthur element. Use
a representative \(s\) in `ConnectedElements`, hence in the determinant
kernel for an even orthogonal group. Suppose the stated smaller-degree
ECR2 and the tensor relations for the allowed additional sizes hold,
and that supported tests admit the prescribed matching sums.

Split each admissible restriction of a full packet occurrence \(b\).
Write \(k\) for a summand and \(d(b,k)\) for the index of an equivalent
connected model \(\rho_d\). Assume every index occurs, the label
\(p_d\) at \(s\) equals the full sign for each occurrence with that
index, and \(p_d=1\) on **every** generic model. This is the part of
the generic label condition needed before passing to orbits. Even
if an outer orbit contains two generic classes, one can retain both
and work with arbitrary tests on the identity subgroup.

Transport the connected models and restricted Haar measure to the
factor via \(\beta\) as specified, with the given inclusion of
Whittaker subgroups and compatible characters. The factor action
\(\eta\) becomes the identity under \(\beta\). Set
\[
 c_d=[G_x:G_x^\circ]^{-1}
       \sum_b\sum_k {\bf1}_{d(b,k)=d}.
\]
Here the subgroup index agrees with the row index in positive degree.
These coefficients are nonzero. Every factor test has a matched
value in the pullback of `ResidualMatch` with representative \(1\).
For every matched pair \((f,z)\) the identity extension \(T_d\)
and the indicated sign give
\[
 \sum_d c_d p_d\,\mathrm{tr}\bigl(\pi_d(f)T_d\bigr)=z.
\]
Every Whittaker functional of \(\pi_d\) is preserved by \(p_dT_d\).
This is the residual character calculation on the full list of
connected models. It makes no claim of uniqueness on that list.
