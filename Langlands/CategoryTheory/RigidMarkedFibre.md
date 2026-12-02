# Marked lifts and fibres of isomorphism classes at a rigid object

For a functor `P : C ⥤ D` and an object `x` of `D`, a marked object is an upstairs object `Y` with an isomorphism `P.obj Y ≅ x`. The relation on these pairs is an upstairs isomorphism compatible with the markings. Forgetting the marking gives a map from the marked quotient to the fibre of the unmarked isomorphism-class map over `[x]`.

Every class in the fibre has a representative whose reduction is isomorphic to `x`. The isomorphism supplies the marking, proving surjectivity. If `x` has trivial automorphisms, any upstairs isomorphism between two representatives in the fibre respects the markings. The discrepancy would be the automorphism of `x` obtained by composing the inverse of one marking, the reduced isomorphism and the other marking. This gives injectivity and the equivalence `forgetEquiv`.

`mapMarked` transports markings along a functor comparing with reduction by a natural isomorphism. The equality for marking-preserving morphisms follows from naturality of the comparison. `forget_natural` shows that forgetting the marking commutes with the resulting maps for every such comparison.

This categorical argument explains the passage from isomorphism classes over a thickening to deformations with a chosen special fibre once rigidity is known in the reduced moduli groupoid. Its use for a rational-isogeny moduli problem also needs a groupoid description of the specific witnesses and their reductions.

- K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Harvard PhD thesis, 2008 edition revised 14 March 2021, §2.2.1 and Corollary 2.2.4.10, for deformations of a fixed closed fibre. Literature ID `lan-2008-pel-thesis-revision-2021`, SHA-256 `a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079`.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals of Mathematics Studies 151, 2001, §III.1, printed p. 91 (PDF p. 99), for the class formulation of the moduli problem. Literature ID `harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
