# Lifting rational semisimple classes

Arthur's rational sum in *A stable trace formula II*, §1, (1.4), uses
semisimple classes in a quotient by an induced central torus. For such
a central extension $q$ in characteristic zero,
`CentralExtension.semisimple_map_iff` shows that a rational point of
any component is semisimple exactly when its image is semisimple.

The forward implication is functoriality of representations. For the
converse, `CentralQuotient.geometric` first extends the quotient to the
algebraic closure. Embed a splitting field in that closure and apply
the common splitting field result for induced tori. The closed central
embedding and the fppf quotient property persist under base change,
as does connected reductivity of source and target.

The criterion in `GeometricTorus` places the extended image point in a
closed torus $T$. Its inverse image is again a torus by
`CentralQuotient.preimage_isTorus`. The subgroup functor of this inverse
image contains the extended source point by naturality of extension of
rational points. Applying the criterion again proves semisimplicity of
the source point.

`CentralExtension.liftSS` chooses a rational lift of a representative
using surjectivity for the induced kernel, and takes its semisimple
class. `map_liftSS` proves that projection recovers the original class.
This choice has no boundedness condition. The pointwise equivalence
also applies when a lift is chosen to satisfy local conditions.
