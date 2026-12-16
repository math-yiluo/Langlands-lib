# Detecting the inducing character in compact types

`ParabolicPair.compactTypeRestriction` restricts a compact type to the zero
Levi of a minimal pair. This is a compact group and the coefficients of the
restricted finite-dimensional representation are continuous. The compact
semisimplicity theorem of `KFiniteDual` applies to this restriction.

Given a `CharacterEvaluation` on a pair module and a nonzero compact
intertwiner into the module, their composite is a nonzero functional by
separation on compact translates. Covariance makes it a surjection of zero
Levi representations to the inducing character. A section exists by
semisimplicity over the group algebra. Applying it to $1$ gives a vector in
the inducing eigenspace where the composite takes the value $1$.

Consequently, in an inducing principal series a fine type occurs precisely
when it is a fine label (`IsFineCompactType.label_iff_occursIn`). The reverse
construction of the occurrence from a character eigenvector is in
`VoganCompactOccurrence`. Since compact intertwiners into a finite direct sum
form the product of the individual intertwiner spaces, occurrence in any one
summand suffices in `IsFineCompactType.label_of_piece`.
