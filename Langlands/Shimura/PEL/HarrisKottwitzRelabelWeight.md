# Invariance of the normalized trace under a change of Hecke label

`HeckeRelabel.trace_eq_of_mem` compares the embedded trait fixed-point sums
divided by their respective transport scalars for $g$ and $g'=kgl$, where
$k,l$ lie in the ordinary level. The two source schemes can be represented
independently, and the coefficient data on the target are shared. The target
level is sufficiently small. No regularity or finiteness assumption is used.

The argument derives the comparison from `HeckeRelabel.tuple`,
`traitFramedFrobenius_apply` and `traitLocalWeight_eq`. In the opposite group
write $d(g)=\operatorname{op}(g^{-1})$. Translation by $x=d(k)^{-1}$
identifies the source levels, since $d(g)^{-1}x d(g')=d(l)$. Precomposing a
frame by $x$ represents the translated level. The underlying Frobenius map
is unchanged. Applying the two frame equations at $x^{\mathrm{unop}}$ and
$1$ gives $x^{\mathrm{unop}}\delta=\delta' x^{\mathrm{unop}}$ by injectivity
of the original frame. The local character is constant on conjugacy classes
by `pointTrace_conj`. Finally `traitFixedPointHomEquiv` and
`HeckeRelabel.homEquiv` give `HeckeRelabel.fixedPointEquiv`, which reindexes the sum of normalized weights, including
when the two sums have infinite support in the `finsum` convention.
