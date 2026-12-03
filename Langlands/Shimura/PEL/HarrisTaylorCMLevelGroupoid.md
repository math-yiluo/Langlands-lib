# The pointed normalized Harris level groupoid

`CMLevelGroupoid` is the full subcategory of the actual polarized Weil level witness groupoid at the transported Harris level. Its objects satisfy the determinant condition with the induced reflex structure and the numerical condition at the given base over `F`. Each arrow retains its underlying rational equivariant isomorphism, along with the property that it carries the polarization up to a rational multiplier and transports the level orbit.

`cmLevelGroupoidClassEquiv` identifies the quotient by isomorphisms with the pointed normalized Harris classes. Equality of classes is equivalent to existence of a witness by `HarrisNumericalWeilLevel.classOf_eq_iff`. The functor from the full subcategory to the ambient groupoid is fully faithful, and each normalized class has a representative satisfying both object conditions.

The isogeny relation and invariant level orbits come from Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed p. 91 (PDF p. 99). The full subcategory is obtained by imposing the Library's normalized object conditions on that witness groupoid.
