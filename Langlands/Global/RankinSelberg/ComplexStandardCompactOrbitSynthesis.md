# Compact orbit synthesis for the complex standard module

Take compact-finite standard vectors \(v,w\), a scalar \(b\), and a group
element \(g\). Left convolution of the profile of \(w\) by the profile of
the rescaled translate \(bR(g)v\) gives the compact profile of another
compact-finite standard vector \(z\). If \(f\) intertwines the compact
action and real Lie derivatives into the smooth carrier of a jointly
continuous Banach representation, then its underlying value on \(z\)
has norm bounded by

\[
C\,\operatorname{ht}(g)^d\,|b|\,\|f(v)\|\,\|w|_{U(n)}\|_\infty.
\]

Here \(\|f(v)\|\) uses the underlying Banach norm, and \(C,d\) can be
chosen independently of the vectors and translating element.

The inverse compact profile of \(w\) belongs to a finite left translation
type. The proof uses a basis of the compact orbit span to express this
weight in the form required by `ComplexStandardCompactTransfer`.
The transfer simultaneously computes the averaged orbit in the compact
Banach standard model and in the target Banach representation. Evaluation
of the compact-model average and Haar inversion identify its profile with
left convolution. In the target, `BanachModerateGrowth` bounds the
operators at \(kg\) by a polynomial in the height of \(g\), using the
bounded height of \(k\) on the compact group. The sup norm of the
inverse compact profile then bounds the weighted integral.
