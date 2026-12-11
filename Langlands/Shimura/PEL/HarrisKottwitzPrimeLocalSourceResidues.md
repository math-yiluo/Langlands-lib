# Residue coordinates of the away reference lattice

Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.4.3.3, uses the reduction of the source lattice to obtain a finite marking from a principal level. The coordinates here come from a basis of the integer reference lattice extended to the integral away adelic span. Its rank is twice \([E:\mathbb Q]n^2\), by extension to the rational algebra of dimension \(n^2\) over \(K\) and the quadratic extension \(K/E\).

For a positive index \(m\) prime to \(p\), reduction of the prime-to-\(p\) profinite integers onto \(\mathbb Z/m\mathbb Z\) has kernel \(m\) times the ring. A compatible family that reduces to zero at \(m\) can be divided by \(m\) by using its value at \(mk\) to define the value of the quotient at every prime-to-\(p\) modulus \(k\). The away adelic comparison carries this calculation to the integral away adeles. Applying it in every basis coordinate gives `awayReferenceResidueCoordinates`, an additive equivalence from the reference lattice modulo \(m\) to the ordered residue coordinates.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
