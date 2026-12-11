# The norm and the arithmetic Artin map on adele-ring units

`Langlands.ClassFieldTheory.Global.Artin.IdeleNormArtinComparison` compares the
idèle norm in NYLL with the norm on the units of the adele ring. It states the
same compatibility for the induced norm on the quotient by principal idèles.
Both norms are given at each place by the product of the local norms over the
places above it.

For a finite abelian extension \(L/K\), the statement gives the kernel of the
arithmetic Artin map on the idèle class group of \(K\) as the image of the
idèle class norm from \(L\). In a square of extensions with upper abelian
extension \(N/M\), it also states that restricting the arithmetic Artin
symbol of an idèle class of \(M\) to \(L\) gives the arithmetic Artin symbol
of its norm to \(K\).

The kernel and restriction formulas are the corresponding global
reciprocity formulas transported through the class group comparison
`nyllIdeleClassEquiv`. The restriction formula uses arithmetic normalization
on both sides.
