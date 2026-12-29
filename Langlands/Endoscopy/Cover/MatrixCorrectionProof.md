# Correcting the matrix section

`matrixCorrection` proves `MatrixCorrectionStatement`, the calculation of
the pinned action and factor in Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, pp. 46–47, (3.1.2)–(3.1.4).

Write $J$ for the torus in the kernel, $i$ for the kernel inclusion and
$s_l$ for the section with matrix part $j(l(w))^{-1}m(w)$. The inclusion
is an embedding by the product and subtype topologies. Each section is
continuous because its matrix part is locally constant. Conjugation by
the corrected matrix still acts on the torus by the prescribed action,
since its correcting element lies in the torus. On each simple root
parametrization the multiplier of $m(w)$ equals the corresponding weight
of $j(l(w))$, by the lift condition. These two multipliers cancel.

In the product $s_l(w)s_l(v)$, first move the second inverse torus factor
past $m(w)$ and substitute the defect of $m$. Reordering in the torus
gives $i(J(d(w,v)))s_l(wv)$ for $d$ equal to `correctedFactor`. Pullback
along $f$ commutes with the action. The hypercocycle equation therefore
makes the pullback of $d$ trivial, so $J(d(w,v))$ is central by hypothesis.

Conjugation by this last element on the kernel is trivial. Consequently
the conjugations by $s_l(w)$ multiply as a group action. Joint continuity
follows by composing with the embedded kernel inclusion. The ratio of two
sections is $i(J(l(w)^{-1}k(w)))$, again central in the kernel. Thus one
lift constructs the action, every lift induces it, and its values at the
initial lift force uniqueness.
