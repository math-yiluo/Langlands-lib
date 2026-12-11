# The reference lattice in the away Tate module

`Dat.awayReferenceLattice` is the integral away adelic span of the integer
reference lattice. Its generators can be taken to be the base changes of
the vectors of an integer basis of the reference lattice. They form a
basis over the rational away adeles.

The integer order preserves the span defining `Dat.awayReferenceLattice`
because it preserves the integer lattice before scalar extension.
`AwayFrame.action_mem_lattice` transfers this property to the actual rational
Tate module via the tensor-algebra linearity of the frame.

An away frame respects the rational away scalars because those scalars act
as the tensors \(1\otimes r\) on both sides of the frame. Restricting this
linear isomorphism to integral scalars sends the reference lattice to
`AwayFrame.lattice`. `AwayFrame.exists_lattice_bounds` applies the Tate
commensurability theorem to the transported basis, giving a common
prime-to-\(p\) bound in both directions.

If the level operators preserve the reference lattice, representatives of
the same orbit give the same transported lattice. The path compatibility
of the orbits also gives path compatibility of lattice membership. The
proof uses the equality of orbits to express the transported frame as a
right translate of the frame at the target. For a loop this proves the
monodromy invariance used in Lan's thesis (2008), proof of Proposition
1.4.3.3, printed p. 161.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
