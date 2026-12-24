# Matching the arithmetic class

`CompatibleLift d z` records two conditions for applying
`AdelicTorusLift`. The idèle cochain $z$ is a two-cocycle for the
action along $d$, and its image in the idèle class group differs
from the restriction of a representative of `arithmeticClasses` by
the coboundary of a normalized one-cochain.

At a finite place, `finite_compatible` takes a normalized cocycle for
the local arithmetic fundamental class. Extending its values to
idèles preserves the cocycle equation by equivariance under the
decomposition homomorphism. The defining local compatibility of
`arithmeticClasses` supplies the one-cochain. Its value at the
identity follows from normalization of the two cocycles.

Over a real place with complex upper place, `real_compatible` assumes
`RealFundamentalClassStatement`. In this case the idèle cochain is
one except at the pair of conjugations, where it is the sign idèle.
Conjugation preserves that idèle, as is seen by applying the
embedding of the completion into the local closure. The local group
has two elements, so the cocycle identity follows by cases. The
comparison with the global class needs just the equation at the
pair of conjugations given by the assumed statement. The comparing
one-cochain is one at the identity and takes the supplied class at
conjugation.
