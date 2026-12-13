# Finite-field twists over the geometric residue field

`VirtualFiniteBaseChangeStatement` starts with a finite field of characteristic
$p$ and order $p^r$, where $r>0$, an abelian scheme over that field and an
invertible prime-local endomorphism. At any place over $p$ it asserts the
existence of a `VirtualTwist` of period $r$ together with an injective rational
algebra map from the original endomorphism algebra. Under this map genuine
Frobenius followed by the unit becomes the rational virtual Frobenius.

This is the base change step of the finite-field construction. Injectivity
allows polynomial relations to be tested before base change. The assertion
concerns the underlying virtual twist, without an action or polarization.
