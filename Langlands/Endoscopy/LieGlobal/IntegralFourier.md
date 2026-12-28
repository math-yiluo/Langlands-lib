# Fourier invariance of integral lattice indicators

Let \(k\) be a number field, \(\psi\) a standard additive character of its
adeles, \(b\) a finite basis of a \(k\)-vector space \(V\) and \(B\) a
nonsingular symmetric bilinear form on \(V\). At a finite place \(v\),
identify \(k_v\otimes_k V\) linearly with a space \(E\) carrying its module
topology and Borel measurable structure. Let \(C\) be a bilinear form on
\(E\) agreeing with \(B\) on the images of rational vectors. Write \(L\)
for the vectors with integral coordinates in the image of the basis
\(1\otimes b_i\), and \(\chi(x,y)=\psi_v(C(x,y))\).

`IntegralFourierStatement` says that outside a finite set of finite places,
for every such identification and form, `selfDualMeasure` for \(\chi\)
is an additive Haar measure \(\mu\) and
\[
  \mu(L)=1,\qquad \mathbf 1_L\in\mathcal S(E),\qquad
  \int_E \mathbf 1_L(x)\chi(x,y)\,d\mu(x)=\mathbf 1_L(y)\quad(y\in E).
\]
The exceptional places can be chosen before the local models.

This is the Fourier consequence of the self-duality in Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §10.5 (2), p. 216,
for lattices from rational bases. The separate identification of a
lattice as a hyperspecial Lie algebra requires group data.
