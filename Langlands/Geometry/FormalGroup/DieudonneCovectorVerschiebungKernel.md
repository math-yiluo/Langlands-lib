# The Verschiebung kernel of primitive Witt covectors

The map `WittCovector.Full.single` puts a coefficient in position zero.
It is the length-one stage of the Witt covector module, on which Witt
scalars act through their zeroth coordinate. It commutes with maps of
coefficient algebras.

Verschiebung shifts every negative entry one position to the right, so a
covector in its kernel has only a zeroth entry. The primitive coproduct
condition for a one-entry covector is the ordinary primitive-element
condition in the coordinate bialgebra. The resulting Witt-linear
equivalence `DieudonneCovectors.verschiebungKernelEquiv` sends a primitive
element to the one-entry covector. Its inverse takes the zeroth entry.

This is the primitive-element identification of Jean-Marc Fontaine,
*Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter III, Proposition 3.2, p. 139.
