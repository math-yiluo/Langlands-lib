# Lattice signs for pinned sections

`AbsoluteWord.LatticeSection` records a pinned section with an additive sign map on a lattice. Applied to each root or coroot, the map gives the label for the section law. The other fields compare the chosen positive roots and the pulled back action with the based datum and lift every Weyl permutation to the group acting on the absolute roots. These are the inputs for the chamber and sign computations in `DiagramSectionChamber` for the comparison in Waldspurger §5.4. The normalization comparison in `DiagramSectionChamber` refers to Mœglin–Waldspurger I.6.3 (13), p. 164.

* `TitsAction.geometricLattice` uses a rational splitting over the coefficient field and a root action differing from the Galois action by Weyl elements. Its sign map evaluates a cocharacter at \(-1\). Additivity follows by evaluating homomorphisms of commutative group schemes at a fixed point.
* `TitsAction.Dual.dualLattice` uses `DualTits.TwistData` on the given based datum. A character \(x\) gives the point \(y\mapsto(-1)^{\langle x,y\rangle}\) of the dual torus. Addition of characters adds the exponents.

In both cases the section law is the pinned Tits product formula and the Weyl lift has coefficient component one. The action on roots is the given automorphism, so a root evaluated after the action pairs with the contravariant map on cocharacters. `LatticeSection.positive_iff` proves that strict positivity on simple roots gives precisely the absolute positive system. On the additive monoid they generate, each element is zero or evaluates strictly positively. Apply this criterion to a root or its negative.

`AbsoluteWord.push` composes the map into the ambient group with an equivariant homomorphism. This leaves the section and absolute action unchanged, so both the lattice structure and the inversion length property pass to the composite. This allows two sections to be compared in one group.
