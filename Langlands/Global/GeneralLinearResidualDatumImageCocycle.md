# Composition of imaginary intertwining images

`DatumGramContour.IsSlotImage hc w v z u` indexes `IsUnitaryImage` by the
permutation $w$ from source blocks to target positions. It requires $w$
to belong to `weylSlots`, so `indexOfSlot` selects its actual Weyl term.
The output is a function on the adelic group.

For any square-integrable inducing form $v$ and any imaginary $z$ the
image exists in every supported slot. The identity slot has image $v$,
by `datumPermutationOperator_one` and the expansion with one constant
coefficient. Negating the input and each output form in an expansion
negates the image.

`IsSlotImage.comp` sends $v$ to $f$ in the slot $tw$ at $z$ if $w$
sends $v$ to $u$ at $z$ and $t$ sends $u$ to $f$ at $z\circ w^{-1}$.
The parameter formula follows from `weylParameter_of_block_class`.
It holds for any of the given Levi retractions. Surjectivity of
`datumBlockEquiv` then identifies the parameter map for $tw$ with
the composite on the entire character space.

The proof uses `imaginaryIntertwiningExistence` with a common compatible
Levi Haar measure, real coordinates and a bump function of integral one.
The three operators act on the same induced Hilbert space. The
first operator transports the real frequency to the coordinates of
$z\circ w^{-1}$. The second can use the same retraction as the product
since its parameter map is unchanged.
`map_comp_of_isImaginaryIntertwiningOperator` gives equality of the
resulting $L^2$ classes. Each finite expansion represents the relevant
class, and `eq_of_ae_inducedRestriction` turns the equality into equality
of actual functions. Applying this argument with an identity factor
proves `IsSlotImage.unique`, and composing with an image in the inverse
slot gives `IsSlotImage.inv`.
