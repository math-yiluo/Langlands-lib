# Tempered transfer on the extended packet table

The tempered input in AGIKMS, Hypothesis 5.1.1, concerns entire character
relations. To use it after adjoining the packets of Theorem 5.4.1, one
must also keep the packets on the two chosen twisted factors at every
tempered key.

`Side.tempered_of_le` treats any side whose untwisted multiset is contained
in the original parameter. Each block at the side is the twist of a block
in this multiset. The original block has Arthur dimension one, and the
character twist preserves this dimension. The presentation at the side
therefore implies temperedness.

`AubertFamily.transfers` copies the GL chart, both matching relations,
the ordered keys and twists, and the induced embedding to the extended
table. It commutes with the change to row coordinates. The decomposition
of the original multiset as the sum of the two parts gives the containment
needed on each side. Thus the two packets used in the endoscopic
distribution at a tempered key are unchanged. This argument includes the
trivial component class and uses no strict degree descent.

`LocalSystem.extend` makes this construction for every extension field.
It takes operators on the new residual packet supports as an input.
No assertion about these operators enters the transfer argument.
The equality of the three packets gives the equivalence of the character
relations in both the row and point conventions. The tempered subset
condition is preserved by the same ambient packet equality.
`extend_hypothesis511` then uses `LocalSystem.boundary` on both systems.
The equivalence holds for every degree bound, independently of compatibility
on the intersection of the tempered and co-tempered ranges.
