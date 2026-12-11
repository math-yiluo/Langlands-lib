# Path transport of integral lifts of full level

Finite étale paths act on the integral away Tate group and the integral twist. The rational transports extend those actions, so transporting an integral Harris frame keeps its lattice and twist integral. Reduction of the transported frame commutes with transport of finite torsion. The two values of a global torsion section are related by the same transport, so an integral lift of an ordinary full level at one geometric point gives a lift at the other.

On a connected test scheme, paths supply integral lifts at all geometric points from a single lift. The lifts give well-defined principal orbits because equality of the ordered finite marking forces equality of orbits. This gives a Harris level whose orbit at any point can be computed using any integral lift there.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
