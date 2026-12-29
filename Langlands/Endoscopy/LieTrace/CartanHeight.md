# Logarithmic estimate for differences of chamber heights

`CartanHeightStatement` is the consequence of the conjugator estimate used
in Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques*, III.4–5, pp. 50–52, specialized to a fixed Cartan subalgebra.
The field is nonarchimedean local of characteristic zero. Take a regular
semisimple point \(x\) with rational stabilizer contained in the prescribed
Levi and let \(K\) be any compact subset of the ambient Lie algebra.
For every regular \(z\) in the Lie centralizer of \(x\) and every \(g\)
with \(\operatorname{Ad}(g^{-1})z\in K\), the statement bounds the diameter
of the chamber heights by
\[
 c\,\max\{1,-\log|D^{\mathfrak g}(z)|_F\}.
\]
Here `logScale` is the factor after \(c\), with the residue-normalized
absolute value. The constant may depend on the Cartan, heights and compact
set. The `chamberHeight` values already use the projection of
`ArthurHeights` and the norm is taken in the common Levi space.

This formulation uses the fact that left translation by a Levi point adds
the same height in every chamber. In the argument of III.5 one may thus
translate by the stabilizer before applying the height estimate III.5(2)
and the conjugator estimate III.4. The statement retains just the diameter
bound used for hull volumes. It does not assert the full norm estimate on
the quotient by the torus. This file states the bound without a proof.
