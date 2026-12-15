# Unramified local data for cyclic unit transfer

`KPTameCyclicUnramified F` gathers consequences of the extension hypotheses of
`KPTameCyclicUnit` through the choice of integral coordinates. For the extension
$E/F$ of degree $d$ it gives compatibility of the valuations, the module
topology, continuity of the character with norm kernel, triviality of that
character on valuation units, and the integral basis property in the sense of
`BaseChange.ResidueRigidity.IsIntegralBasis`. It also gives the residue field
size $q_E=q_F^d$ and a pair of irreducible elements of the two valuation rings
related by the field embedding.

## Proof

`kpTameCyclicUnramified` obtains valuation compatibility from the extension
property, giving the integrality equivalence for scalars. Together with the
assumed coordinate criterion this proves the integral basis property.
`kpFactorModuleTopology` gives the module topology and therefore continuity of
the scalar embedding.

Realize the extension over the same $p$-adic base and identify the supplied
topological data with the canonical ones. As in `KPTameCyclicNonelliptic`, the
existence of a base element mapping to a uniformizer forces equality of the
absolute ramification indices. `CyclicInductionCharacter` now gives continuity
and describes the kernel by divisibility of the order, which is zero on units.
`AuxiliaryUnramifiedIntegers` gives both the residue cardinality and preservation
of irreducibility for the image of a base uniformizer. The numerical tameness,
roots of unity and generator hypotheses are retained for compatibility with
the cyclic matching statement.
