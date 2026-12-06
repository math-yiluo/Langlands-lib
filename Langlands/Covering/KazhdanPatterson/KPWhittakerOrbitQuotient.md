# The finite dot-action quotient for the Kazhdan–Patterson count

`kpWhittakerLattice` is the additive subgroup of integral vectors defined by
`IsKPWhittakerLatticeVector`. The dot action induces a permutation action on
its quotient, `KPWhittakerLatticeQuotient`. Reduction of each coordinate modulo
`n` gives finite representatives when `n` is positive.

The dot action preserves the coordinate sum. Consequently the lattice test
for the difference between a vector and its translate is precisely coordinatewise
divisibility by `n`. This proves `kpWhittakerLatticeClass_fixed_iff`, which
identifies the stabilizer of the lattice class with the stabilizer modulo `n`.
The map sending a vector to its lattice class therefore sends free orbits to
free orbits. Two free vectors have the same orbit of lattice classes exactly
when they are related by `KPDotOrbitImageRel`. `kpWhittakerFreeOrbitsEquiv`
uses this criterion and lifts a representative of every free orbit to an
integral vector.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §I.3, printed pp. 77–80 (PDF pp. 44–47). The lattice occurs on p. 77,
the dot action and its sum invariance on p. 78, and the orbit count in Theorem
I.3.5 and its proof on pp. 79–80. Literature ID
`kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
