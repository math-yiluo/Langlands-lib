# Simultaneous Whittaker normalization on centered strings

`stringIdentity` proves `StringIdentityStatement` from the
equal-exponent identity and its row reduction. The proof uses the
product-functional construction of `TwistedGL.RowNormalizationProof`
with ordinary permutation of the factors.

## Tempered blocks

Choose a nonzero Whittaker form on each irreducible tempered
representation as a function of that representation alone. For two
isomorphic blocks, pull the form on the source across an arbitrary
equivalence. By multiplicity one on the target, the result is a
nonzero scalar times its chosen form. Rescale the equivalence by
this scalar. The new map pulls the target form back to the source form.

The product of the chosen forms is nonzero by testing on one pure tensor.
The formula for the Levi action on pure tensors gives Whittaker
covariance. Permuting the factors permutes the forms and preserves the
product, including under transport back to the original shape. This
proves `LeviNormalized`. For a common shift, the parameter is fixed
and is equal across every inversion. The block identifications give
the rank isomorphisms, so `EqualExponentStatement` applies for every
shift with this one normalization.

## Standard modules

Choose the Jacquet family attached to the product of the forms in each
row, using `GenericIntertwining.BlockModels.jacquetExistence`. Its value
at the row exponents gives a nonzero Whittaker form on the row standard
module via the real-to-complex induction equivalence.

To compare values for two isomorphic rows at a parameter $s$, continue
along the line $s+zd$ where $d_i=-i$. Extend a section of the source
by its restriction to the maximal compact subgroup. Applying the induced
block maps gives another flat family, since these maps act on values
independently of $z$. The two chambers contain a common point far enough
along the positive real ray. On a neighborhood of this point the
integrands agree by the block pullback equations. Analytic continuation
gives equality at $z=0$. Thus the induced row maps preserve the chosen
forms, including at the parameters of reducible standard modules.

## Two orders and descent

Transport the reversal presentations, tempered rows and Jacquet forms
together along the equalities expressing stabilization. The product
argument on the row standards now proves `StandardNormalized`. Flattening
the rows gives the corresponding permutation $w$ of the tempered blocks.
For the sorting permutation $r$ the new permutation is $r^{-1}wr$.
The chosen individual forms still match because they depend only on
the representation. The product argument gives the sorted normalization
with the same block maps.

Finally `TwistedGL.stringProjection` supplies strict row order, tempered
blocks, regular reversal presentations and the sorted order. Applying
its standard-module conclusion to a Speh family gives unitarity and
the quotient property of the row images for each such presentation.
`CoTemperedRowsStatement` supplies the unique descent and the operator
identity on induction of the images.
