# Assembling the invariant sum from bounded representatives

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–13,
indexes (1.4) by rational classes in the quotient. A term of the sum also
uses a rational point in the source group to form a descendant.
This module derives a construction of `InvariantSum` from such terms.

`InvariantTerm.AtRep` asks for equality of the component and point of a
term with those of a `RationalFibre.BoundedRep`. Its `spec` lemma projects
this equality to the rational class and transports boundedness at the
same time. `InvariantSum.ofBoundedReps` uses the image levels and the
fixed representative of each quotient class. For every nonzero weight it
takes the given term at a bounded representative. Integrality of the image
almost everywhere follows from `localSection_mem_quotientLevels` when the
source levels contain the distinguished integral subgroups almost
everywhere in each component.

The term field is the supplied family itself. Thus `compatible_ofBoundedReps`
uses the given factorization of each raw coefficient and the given rows
used by the expansion at each contributing class, with no change of
measures or transport of rows.

`eventually_exists_of_boundedReps` assumes the induced class-number and
rational component ratio statements. For sufficiently large finite sets
of places containing all infinite places, take levels hyperspecial outside
the set and satisfying the preceding integrality condition. Given any
predicate on terms, suppose each bounded representative in the fibre
admits a term at that point satisfying the predicate. Apply
`RationalFibre.eventually_boundedRep` and choose one such term for each
nonzero weight. This gives a sum whose terms all satisfy the predicate.
Existence of the descendant data at the specified points remains a hypothesis.
