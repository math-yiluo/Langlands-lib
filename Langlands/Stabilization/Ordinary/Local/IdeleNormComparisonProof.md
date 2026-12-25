# From equality of fundamental classes to an adelic norm

`Langlands.Stabilization.Ordinary.Local.ideleNormComparison` proves
`IdeleNormComparisonStatement` by comparing the two coefficient maps on
Tate cohomology, then lifting the resulting norm through the idèle sequence.

## Comparing the maps

For a finite group $G$, let $a$ be the given Tate class with coefficients in
$A$, and let $D$ be free over the integers. The degree $-2$ case of
`Langlands.Tate.freeTensorCup` gives a bijection, of which the proof uses
only surjectivity,
$$
\widehat H^{-2}(G,D) \xrightarrow{\ a\smile-\ }
\widehat H^0(G,A\otimes D).
$$
Given two maps from $A$ into $C$ that agree on the image of $a$, naturality of
the comparison with ordinary degree-two cohomology gives equality of the
images in Tate degree two. `tensorCup_naturality` now gives equality of the
induced maps on the whole degree-zero group by the displayed surjection.

## Lifting the norm

Use a short exact sequence $P\to J\to C$ of integral representations. Tensoring
with $D$ preserves short exactness by `FreeTensor.flat_tensorRight_shortExact`.
For maps $f,g:A\to J$ as in the statement, apply the comparison above to their
composites with $J\to C$. Naturality of `zeroClass` (`zeroClass_naturality`) identifies the images
of an invariant $x$ modulo norms. Their difference in $C\otimes D$ therefore
has the form $N_G t$ by `zeroClass_eq_zero_iff`.

Lift $t$ to $y\in J\otimes D$. Equivariance commutes with the norm, so
subtracting $N_G y$ from the original difference produces an element of the
kernel. Exactness lifts it to $z\in P\otimes D$. The lift is invariant by
injectivity and equivariance of the first arrow. Finally
`ideleCoefficientSequence_shortExact` specializes this argument to the
principal embedding and the idèle class quotient.
