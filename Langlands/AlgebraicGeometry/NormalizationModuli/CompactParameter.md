# Quasi-compact parameters for finite schemes

`ExtendsFieldPoints p` for $p:P\to S$ means that for any family of fields
$K_i$, any map $g:\operatorname{Spec}(\prod_i K_i)\to S$ and any family of
$P$-points over the restrictions of $g$ to the individual factors, there is a
single $P$-point over $g$ with those restrictions. This relative extension
property is used here as an elementary sufficient condition for quasi-compactness.

Over an affine open $U$ of $S$, take the residue fields of all points in
$V=p^{-1}(U)$. The corresponding maps to $U$ assemble into a map from the
spectrum of their product by the universal property of the product of rings.
The extension property gives a map to $P$ with range exactly $V$, making $V$
compact as the continuous image of an affine scheme. This proves
`ExtendsFieldPoints.quasiCompact`.

`parameter_extends` and `parameter_quasiCompact` apply this criterion to any
`FiniteFlatSubschemeParameter.Parameter X` for $X$ finite and locally of finite
presentation over $S$. After pulling $X$ back to the product of fields, the
individual fibres are closed subschemes of an affine scheme. Their rings are
therefore quotients of the single finite algebra of global sections. Use
`NormalizationModuli.ProductFields` to lift the ideals classified by the given
points to a finitely generated ideal of that algebra. It defines a closed family
locally of finite presentation, flat because all modules over the product are
flat. The classifying map extends the given points by uniqueness in the
parameter property. The argument does not require any bound on Hilbert polynomials.
