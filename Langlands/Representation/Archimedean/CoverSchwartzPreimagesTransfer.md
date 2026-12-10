# Transfer of holomorphic Schwartz preimages along an induced quotient

`CoverInducedFamilyQuotient` describes a quotient from the family induced from
`S` to the family induced from `P` on the same cover. It relates their
parameters by a complex affine map. In the compact picture there is a fixed
continuous compact-equivariant linear map with a continuous linear right
inverse. Maps of normalized sections commute with restriction to the compact
group and transport integrated Schwartz actions, including their absolute
integrability.

`hasHolomorphicSchwartzPreimages_of_coverInducedFamilyQuotient` applies the
source preimage property to the image of the given compact set. The inverse
image of the resulting open set is open and contains the original compact
set. The compact quotient sends the source generator to a compact-finite
target generator. The target preimage operator is the source operator at the
affine image of the parameter composed with the continuous linear right
inverse. Joint continuity follows by composition, and weak holomorphy follows
by composing each scalar test with the affine map. The integrated action on
the image of the source generator is the compact quotient applied to the
chosen lift, which equals the original target vector.

This is the passage through a split quotient used in the reduction to minimal
principal series in Bernstein–Krötz, *Smooth Fréchet globalizations of
Harish-Chandra modules*, Theorems 11.5–11.6 and §12. The lemma takes the quotient
and its compatibility with integration as hypotheses.
