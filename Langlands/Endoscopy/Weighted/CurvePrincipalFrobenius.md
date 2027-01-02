# Frobenius on principal points of the geometric curve

On an integral Noetherian geometric curve, `genericAction` gives a
multiplicative automorphism of the generic sections of a group pulled
back from the original curve. It uses any coefficient automorphism
$\tau$ of the algebraic closure over the ground field.

The coefficient changes for $\tau$ and $\tau^{-1}$ compose to the identity
on the curve by functoriality of spectrum and pullback. The same relation
holds for the induced generic maps viewed over the original curve. To see
this, compose with the monomorphism from the spectrum of the generic
stalk and use the two defining triangles of the generic maps. On sections,
the base change equivalence turns the two actions into precomposition
with these generic maps, proving cancellation in both orders.

## Principal points

Consider the frame diagram for a smooth separated curve of relative
dimension one over a finite field, with the preceding geometric hypotheses
and a commutative group smooth after geometric base change. In any frame
coordinates `principal_preimage` proves surjectivity on the principal
subgroup. Take a generic section representing a given principal adele.
Apply the inverse of `genericAction` for geometric Frobenius and take the
adele of the resulting section. Compatibility of diagonal restriction
with coefficient change gives a preimage.

For orbit coordinates of an affine group, `principal_bijective` proves
bijectivity of the Frobenius endomorphism of the principal group acting
on the truncation, for any admissible degree kernel. In fact the adelic
map is injective by the coordinate formula `action_eq`, since each cyclic
local action is an automorphism. This gives injectivity on the principal
group, and the preimage just constructed belongs to that group.
