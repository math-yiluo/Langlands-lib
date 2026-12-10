# Conjugacy and norms of split similitudes

The split group coordinates identify stable conjugacy with ordinary conjugacy.
An ambient matrix conjugator projects to a general linear conjugator, and
equality of multipliers lets the pair consisting of that projected conjugator
and the unit multiplier act by conjugation in the similitude group.
Regular semisimplicity of the preferred general linear component follows by
evaluating in a field factor on which the preferred idempotent is nonzero.
The evaluation is a field embedding, so separability of the characteristic
polynomial descends along it.

The preferred projection commutes with the ordered product defining the norm.
The same is true of the multiplier, viewed in rank one through
`scalarGeneralLinear`, the multiplicative equivalence obtained from the ring
equivalence for one-by-one matrices. Consequently `isNormOf_iff_split`
identifies norm association with general linear norm association and the
equality of scalar norms.

The proof of `isTwistedConjugate_of_isNormOf` compares the two norms in each
factor and uses `cyclicNormLemma` in ranks \(n\) and \(1\). These applications
use the cyclic algebra form of the general linear norm comparison, whose
field case is treated by Arthur and Clozel in *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter I, §1. The
pair of resulting twisted conjugators lifts through the split group
equivalence.
