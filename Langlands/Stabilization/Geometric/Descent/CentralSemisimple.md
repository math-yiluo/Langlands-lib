# Central semisimple parts

Arthur, *A stable trace formula II*, Theorem 1.1(b) on p. 15 and
Proposition 2.1 on p. 18 distinguish the central and noncentral cases.
`CentralΓ` tests the conjugacy class of the semisimple part in the
quotient by the common torus. `CentralΔE` tests all the invariant indices
in the support of the transfer row, using the same convention for the
semisimple support as `DistributionBasis.semisimplePart` from the
geometric coefficient construction of *A stable trace formula I*, §7.
These definitions apply to the full bases and do not impose ellipticity
or admissibility. In particular `CentralΔE` is a support test. It does
not assign a rational conjugacy class to an endoscopic distribution.

`CentralSection` means membership in the scheme-theoretic centre on the
base field. This tests commutation after arbitrary pullback. A central
section is fixed by rational conjugation, so the centrality of a local
class can be tested on any representative, one place at a time.

## Comparison with lifts

A flat surjective group homomorphism preserves the centre. For the
converse `CentralQuotient.central_map_iff` uses the neutral preimage
equality from `RationalComponentRatioStatement` as an explicit hypothesis.
For a central section downstairs the identity of the whole quotient
factors through the full centralizer, and by connectedness through its
neutral component. Every test point upstairs therefore belongs to the
preimage of that neutral component. By the stated equality it belongs to
the neutral centralizer upstairs, so commutes with the given lift on
every test scheme. This proves centrality of the lift.

Applying the comparison at the places in the finite set proves
`centralΓ_iff` for any chosen lift of the semisimple class. Taking the
union over the transfer row proves `centralΔE_iff` for the full
semisimple support upstairs. The reverse implication uses the existence
of a representative of each invariant semisimple class.
