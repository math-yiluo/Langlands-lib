# The augmentation cotangent map of primitive covectors

Let \(I\) be the counit ideal of a coordinate bialgebra over a perfect field
\(k\) of characteristic \(p\). The zeroth entry sends a primitive Witt
covector to a class in \(I/I^2\). The map is linear over \(W(k)\), acting on
\(I/I^2\) by the zeroth scalar coordinate. It is natural for bialgebra
homomorphisms by the induced map of cotangent spaces.

The proof uses the coefficient algebra modulo \(I^2\). Its image of \(I\)
is square-zero, and every entry of a primitive covector belongs to \(I\).
In a square-zero ideal, adjacent-window stability allows each addition or
scalar coefficient to be computed starting at that coefficient. Addition is
therefore coordinatewise. At coordinate \(-i\), scalar multiplication uses
the residue of the scalar after \(i\) inverse Frobenius twists. The twist at
the zeroth entry is the identity.

Frobenius raises the zeroth entry to the \(p\)th power, which belongs to \(I^2\).
The map consequently factors as `DieudonneCovectors.cotangentQuotient`
through the primitive Witt module modulo the image of Frobenius.

For finite group schemes this is the map in Jean-Marc Fontaine,
*Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter III, Proposition 4.3, pp. 146–148.
