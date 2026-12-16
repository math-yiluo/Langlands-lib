# Local transformation laws along the inducing lines

`outsideParameters` records the two uniformizer values of the twisted
Levi character at each finite place outside a specified finite set.
The set is arbitrary. In particular, the local characters can be ramified.

`IsInducingCharacter.hasOutsideType` gives the corresponding local
Borel law for the twisted form. Factor the image of a local Borel point
into a unipotent point and the Levi point with the given diagonal entries.
Apply the twisted inducing equation to this product. The computation of
the local multiplier identifies exactly its three scalar factors, namely
the half modulus, the original Levi character and the parameter character.

`LeviEigenform.exists_outsideParameters` extends the norm-one eigencharacter
of a split-equivariant, left invariant form to the full Levi. The same
extension is used for all imaginary parameters. The uniformizer values
then lie on a unitary line at each place, in any real linear coordinate
on the relative parameter space. Finally `exists_outsideParameters`
uses split equivariance and invariance from square-integrable induction
to make the choices simultaneously for a family of Levi eigenforms.
