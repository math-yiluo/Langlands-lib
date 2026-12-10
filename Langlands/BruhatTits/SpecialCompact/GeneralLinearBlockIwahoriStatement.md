# General congruence factorization and the block Iwahori basis

`GeneralLinearPrincipalBlockComparisonStatement` identifies the factors
obtained from the general congruence construction in the identity
representation of `GL_N`. For positive rank and positive principal level,
each point in the pulled-back congruence subgroup has an ordered product
of points in its opposite unipotent, centralizer and unipotent
intersections. Under the general linear rational point equivalence these
three factors lie in the concrete lower, Levi and upper intersections
of the same principal level subgroup. The comparison uses the diagonal
cocharacter of the specified block shape over a field with a valuative
relation.

`GeneralLinearBlockIwahoriRecoveryStatement` includes that comparison
and `BlockIwahoriBasisStatement` at every rank over the supplied p-adic
field. The latter requires a compact open subgroup inside each
identity neighborhood, bijective ordered block multiplication and
the two weak-chamber conjugation containments. The topology and
absolute value are those of the supplied `TopologicalData`.

The comparison specializes the Library's `exists_linearCongruence_triple`
in `SpecialCompact.CongruenceBasis.LinearSetting` to the principal matrix
subgroups of `Langlands.Representation.Conductor.PrincipalCongruence`.
