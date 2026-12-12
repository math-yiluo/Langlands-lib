# General linear Borel coordinates for the leading blocks

A continuous equivalence of coefficient rings acts entrywise on general linear groups. The diagonal condition and the upper unitriangular condition are preserved by the equivalence because it preserves zero and one and is injective.

`linearDiagonalRingEquiv` uses the singleton parabolic to identify the transported diagonal subgroup with the Levi of the standard Borel. `linearRadicalRingEquiv` identifies the transported upper unitriangular subgroup with the radical of that Borel. Their product analogues `linearDiagonalEquivPi` and `linearRadicalEquivPi` apply these identifications to the factors of a product of coefficient rings. The embedding identities retain the underlying ambient matrix units, so the charts can be used to transport diagonal conjugation on the radical.

These derived coordinate formulas apply to the general linear factors of a standard similitude Levi and to its upper coefficient cycle.
