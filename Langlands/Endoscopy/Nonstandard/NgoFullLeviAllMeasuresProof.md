# Ngô's nonstandard fundamental lemma at the full Levi pair

The theorem `ngoFullLevi` proves `PrescribedDiagrams.AllMeasures.NgoFullLeviStatement`
from `UnitTransferAllMeasures`. Its hypothesis is the proposition
`Langlands.Ngo.NonstandardStatement` for Ngô's Theorem 1.12.7. The conclusion
concerns the Laurent series field of a finite field of good residue characteristic
for the isogeny. Both Levi subsets are the full sets of simple roots.

## Realizing the stable values

Apply `laurentRealizationSteps` with the one-sided realization
`laurentHalf` and the three compatibilities `pairedFrame`,
`pairedDiscriminant` and `pairedHaarTransport`. For the specified unramified
quotient, invariant frame and induced diagrams, the construction twists both
sides along a common torsor. The two applications of the one-sided result give
unramified stable Lie families with the prescribed diagrams. The second frame
sends $v$ to $(\mathrm{realPush}\,\psi)(e(v))$. Both families are fixed before
the choice of measure systems.

Now take any two measure systems and integral regular parameters satisfying
`PairedAt`. In each chart supplied by this condition, `laurentHalf` uses
`laurentPinned` for the integral model and the regular characteristic
parameter and `laurentCameral` to identify the chart torus with the
cameral torus. At the full Levi, `fullLeviUnitSum` expresses the stable
value as a discriminant factor times an ordinary class sum.
`localOrbitSection` compares this sum with the stable integral of the Lie
section. The representatives for the identity embedding are the endpoints
of the rational class transporters. The Lie section coordinates identify
the integral lattice conditions, and pushing the chart measure to the
cameral torus preserves the induced stabilizer measures at those endpoints.
This gives the pinned orbital integral with the required quotient measures.

The frame compatibility and the
descent square identify the second characteristic parameter with the image of
the first. Thus the two pinned orbits fit into one `LocalPair` $P$.
The Haar transport result in the two lattice charts gives `CameralHaar` for
the image measures $dt,du$. The equality of the two discriminant factors gives
a single scalar $d$ with stable values
$$
 d \cdot P.s.\mathrm{orbital}(dt)
 \quad\text{and}\quad
 d \cdot P.t.\mathrm{orbital}(du).
$$

## Applying the fundamental lemma

`ngoFullLeviReduction` takes this realization and applies the given
nonstandard fundamental lemma to $P,dt,du$ with the `CameralHaar` witness.
Multiplication by $d$ preserves the resulting equality of integrals.
`FullLeviTransferProof.coefficient_eq_one` gives the coefficient $1$ for this
Levi pair, so the equality is exactly the one in `PairedLocalIdentity`.
The argument works for every choice of the two measure systems.
