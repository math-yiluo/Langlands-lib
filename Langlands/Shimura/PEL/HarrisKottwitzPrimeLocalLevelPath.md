# Path transport of finite markings from principal Harris levels

An away frame transported along a finite étale path is realized on the same abelian scheme with the same localized identification. The marking on its integral away Tate group transports along the path because the rational identification commutes with transport and the integral Tate group injects into the rational Tate module. Evaluating at an invertible torsion order gives the transported finite marking.

At principal congruence level, a chosen frame at the target of the path represents the same orbit as the transported frame. Their lattice is the same, and the congruence condition makes their reductions equal. In particular, every loop at the reference point fixes the reduction of the orbit. This is the finite marking used in the ordinary full level comparison of prime-to-residue-characteristic PEL structures, as in Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.4.3.3.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
