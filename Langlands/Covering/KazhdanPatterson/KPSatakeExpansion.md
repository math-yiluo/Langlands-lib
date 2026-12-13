# Spherical parameters in the KP spectral comparison

`KPHasIsobaricParameters D u` asks for a spectral system attached to the isobaric datum $D$ whose Euler polynomials agree with those of $u$ away from a finite set. Agreement is tested where both systems are defined.

`KPSatakeExpansion` uses the spherical Hecke algebras for a family of local fields outside $V$. `KPFiniteSatakeExpansion` takes these fields to be the completions of the given number field. For any finite collection of spherical tests the covering and linear sums must converge to a common value. The characters occurring in the sums must be Satake characters, uniformly bounded over the indices on each test, with complex conjugation realized simultaneously by another test.

The family indexed by $A$ prescribes parameters for cuspidal singletons on the linear side and the corresponding discrete fibres on the covering side. Membership in a fibre forces equality of parameters, and the converse is required for nonzero discrete coefficients. Each nonzero auxiliary covering term must have isobaric parameters for some datum of cardinality different from one. Each nonzero linear term must have isobaric parameters for its own index.

`KPSatakeExpansion.specialize` selects one member of the family. It takes an attached cuspidal system with the prescribed Euler polynomials and the signed coefficients on the selected terms. Two Satake characters agree precisely when the parameters agree. One direction follows by evaluating the standard generators and using determination by the standard scalars. The other follows by uniqueness of the Satake character. Consequently the fibre conditions hold for characters, and equality of characters implies equality of the corresponding Euler polynomials away from the exceptional sets. These give the support and Euler conditions of `KPHeckeExpansion`, with the same sums.

This is a sufficient condition derived from the spherical separation argument in Mezo, *Comparisons of general linear groups and their metaplectic coverings II* (2001), equation (45) and §13, pp. 572–575. Existence of the simultaneous expansions remains an input to the specialization theorem.
