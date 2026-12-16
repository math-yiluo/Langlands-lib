# Character factors under a change of local group

`IsSectionCharacter μ f l` says that the function `l` of the test index is a
constant multiple of the distribution character of a single irreducible
admissible representation evaluated on `f`. The representation has carrier
in `Type`, as in `AutomorphicObject` and `KPCellCompetitor` here.

`IsSectionCharacter.pullback` starts with this condition for the transported
family on a second countable target group. It proves the condition for the
original family, with any Haar measure on the source. Pulling the representation
back preserves irreducibility and admissibility. The distribution identity
`BaseChange.distribution_comp_equiv` uses the pushforward of the source Haar
measure. Uniqueness up to scaling of Haar measure and
`BaseChange.distribution_smul_measure` absorb the change to the specified
target measure into the constant multiplier.

`IsSectionCharacter.linear` gives dependence on finitely many ordinary
character values by bundling the representation as an `AutomorphicObject`.
`IsSectionCharacter.cover` gives the analogous conclusion for anti-genuine
tests and `KPCellCompetitor`. If all its character values vanish then the
empty set suffices. Otherwise `genuine_of_distribution_ne_zero` forces the
prescribed scalar action of the coefficients. In this case the singleton
consisting of that genuine representation suffices. These are the two local
dependence conditions used by `sectionFamily_compare`.
