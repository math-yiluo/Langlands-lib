# The height of a split root chart

The split chart for the archimedean rank-one reduction in AGIKMS v3, §2.6, pp. 52–53, uses the pinned representative of §2.7, Proposition 2.7.3, pp. 58–59. This module computes the Iwasawa height needed by `SplitDirection` directly from that chart.

For $F=\mathbb R$ or $\mathbb C$ put $h=\log(1+\|x\|^2)$ and $r=\exp(h/2)$. The group element at which the smooth induced section is read is the **inverse** chart. `split_chart_inverse` gives its compact, diagonal and unipotent factors. The proof uses
$$
\begin{pmatrix}x&1\\-1&0\end{pmatrix}
=\frac1r\begin{pmatrix}x&1\\-1&\overline{x}\end{pmatrix}
\begin{pmatrix}r&0\\0&r^{-1}\end{pmatrix}
\begin{pmatrix}1&\overline{x}/r^2\\0&1\end{pmatrix}.
$$
In Lean this holds over `RCLike F`. The identity $r^2=1+x\overline{x}$ verifies the determinant, and the adjoint of the compact factor equals its inverse.

`SplitIwasawa` requires a continuous homomorphism from $\mathrm{SL}_2(F)$ taking the unitary subgroup into the chosen maximal compact and the upper unipotent subgroup into the nilradical. The positive diagonal with first entry $e^t$ must map to $\exp(tH)$, with $H$ a positive multiple of the trace dual of a positive root. `SplitIwasawa.chart` evaluates the Iwasawa height of the image of the inverse chart as $(h/2)H$ by the parabolic height formula.

Finally `SplitIwasawa.normalized` takes the real part of a strictly positive exponent and rescales it to have value two on $H$. This gives `SplitIwasawa.direction`, a positive exponent with height exactly $h$ on this chart. The compatibility of the homomorphism with the parabolic remains a hypothesis.
