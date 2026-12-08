# The Weyl action on block determinant parameters

Let \(B\) be an ordered block shape and let \(C=B.\mathrm{permute}(\sigma)\).
The coordinate permutation sends block \(\sigma i\) of \(B\) to block
\(i\) of \(C\), preserving each position inside that block.
`blockPermutationWeylParameter` is the pullback of complex parameters
along the target Levi limit, inverse Weyl conjugation and the source
Levi inclusion.

`characterRestrict_blockLeviIsoOfPermutation_blockDeterminant` computes
the restriction of a source Levi determinant to the target Levi.
The determinant of source block \(\sigma i\) becomes the determinant
of target block \(i\). On every test scheme, the conjugation formula
`permGL_symm_conj_apply` takes the entries at the two source indices
to the corresponding target indices.

`characterRestrict_blockLimitHom_blockDeterminant` identifies the
pullback of a Levi block determinant by the block limit with
`parabolicBlockCharacter`. In matrix coordinates the limit keeps every
diagonal block, so the two determinants agree.

`blockPermutationWeylParameter_determinantParameter` applies both
identities and the restriction from the source parabolic to its Levi.
Linearity and reindexing the sum of tensor products give
\[
\operatorname{blockPermutationWeylParameter}
  \bigl(\operatorname{determinantParameter}(B,s)\bigr)
  =\operatorname{determinantParameter}\bigl(C,i\mapsto s_{\sigma i}\bigr).
\]
This computes the character pullback `weylParameter` used by the
adelic intertwining operator.
