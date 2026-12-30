# A common tame level for the chart

Write $H$ for the chart point of the shift and $a$ for the left
translator. Use the section equivalence to identify generic points with
geometric points. `source` sends $p$ to $aH^{-1}pH$, and `move` is its
inverse. For $b_\sigma=H(\sigma H)^{-1}$ the group law gives
\[
 \operatorname{move}(\sigma\operatorname{source}(p))=
 H(a^{-1}\sigma a)H^{-1}\,b_\sigma\sigma(p)b_\sigma^{-1}.
\]
By the corrected Galois action on the model, the second factor is
integral for integral $p$. Thus integrality of the first factor suffices
for integrality of the product. Conversely, if a translated fibre is
stable, take a section lifting the specified reduction. The product at
this section is integral by stability, so cancellation gives integrality
of the first factor.

`exists_level` constructs an open subgroup containing the fixing
subgroup of the framed tame field. Intersect the kernel of the action
on the weight lattice with the stabilizers of $a$, of the chart root
vectors and of the values of the root characters at the shift. The
weight kernel is open since fixing the chart conjugator and trivializing
the torus lattice action suffice. All other stabilizers are open, and
there are finitely many roots. The fixing subgroup acts trivially on
weights since it realizes the same tame operator as the identity. It
fixes the root vectors by the chart hypotheses, the translator by
assumption, and the root values since they are prescribed tame powers.
These conditions are collected in `Fixed` for use in testing derivatives.
