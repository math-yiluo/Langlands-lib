# Whittaker normalization on a product of supercuspidal representations

For a block shape \(B\) of \(n\) and smooth complex representations \(\pi_i\)
of its factors over a p-adic field \(F\), `ProductWhittaker.productRep` denotes
their normalized product induction \(I\). The map `ProductWhittaker.value`
is evaluation \((x,g)\mapsto x(g)\) in the external tensor of the blocks.
These are local abbreviations for the functor of `Induction.BlockFactors`
and evaluation on smooth induced sections. They express the normalization
test in the same model as `CuspidalWord.induced`.

Suppose \(B^{\rm rev}=B\) and the field involution preserves the nontrivial
unitary additive character \(\psi\). Let \(S\) be a linear endomorphism of
\(I\) intertwining its action with the pinned twist \(\theta\). Assume the
Whittaker functionals of \(I\) for the entrywise character form a line.
`ProductWhittaker.fixes` proves that every one of them is fixed under
precomposition with \(S\), provided some nonzero Levi Whittaker functional
\(\omega\) satisfies
\[
   \omega((Sx)(1))=\omega(x(1))\quad\text{for all }x\in I.
\]

First identify the product with induction at parameter zero by the
blockwise zero twist equivalences and then with the section model of
`GenericIntertwining.BlockModels` by `source`. The tensor of identity maps
is the identity, so this identification preserves evaluation at every
point. The Levi tensor actions also agree by `twistedBlocks_zero_representation'`.
By `JacquetTransport.twist_long` and symmetry of the shape, the signed
block reversal \(w\) is fixed by \(\theta\). Apply the identity at one
to \(I(w^{-1})x\). Intertwining now gives preservation of the coefficient
at \(w^{-1}\). Conjugate \(S\) by the model equivalence, transport the
Whittaker line along it and apply `fixes_of_longCoefficient`.

`ProductWhittaker.supercuspidal_line` supplies the line hypothesis for
positive total rank and supercuspidal factors in any order. Write all
positive ranks as successors. The supercuspidal Kirillov theorem gives
Whittaker type for each factor and `normalizedProductWhittakerType`
passes it to the induction. The standard and entrywise characters agree
in positive rank. This argument extends the product calculation in
`TwistedAubert.WhittakerEmbedding` to an arbitrary block shape and family.
