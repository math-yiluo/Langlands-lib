# Proof of the parameter comparison

`Langlands.Endoscopy.Weighted.CentralProjection.parameterTower` proves
[ParameterTowerStatement](ParameterTower.md). As there, \(Z_S\) denotes
the fixed centre `center S` of the first system; write \(Z'_S\) for that
of the second.

Two representatives of a class differ by an element of \(Z_R\).
Evaluating this difference shows they give the same values on every
root in \(R\). The representative \(1\) then gives the base formula.

For each possible surviving set \(S\) with nonzero relative index,
take the image of \(Z_S\) in \(T/Z_R\). Its cardinality is that index
by `Subgroup.relIndex_ker` applied to the quotient map. These images
are finite, and their union is finite since \(I\) is finite. Every
elliptic class lies in the union because its representative is fixed
and annihilates all the surviving roots. Taking the underlying
quotient class embeds the elliptic parameters into this union.

The fixed-point and evaluation hypotheses give \(f(Z_S)=Z'_S\)
and \(f^{-1}(Z'_S)\cap F=Z_S\) for every \(S\). To compare the
relative indices in \(Z_L\) and \(Z'_L\), pull back the subgroup
\(Z'_S\) using `Subgroup.relIndex_comap`. Intersecting with \(Z_L\)
has no effect on the index and replaces this pullback by
\(Z_S\cap Z_L\).

Sending the chosen representative through \(f\) and taking its
class is independent of the choice by the image formula for \(Z_R\).
The inverse-image formula applied to the difference of representatives
proves injectivity. Surjectivity follows by lifting in \(Z_M\).
The base maps to the base, and evaluation compatibility identifies
the children. The index calculation therefore restricts the bijection
to elliptic classes, and removing the base gives the equivalence of
proper lifts required by `StableTower.Matches`. Along it the children
are equal, the indices agree and the multiplier is one.
