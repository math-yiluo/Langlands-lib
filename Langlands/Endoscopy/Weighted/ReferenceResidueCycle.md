# The geometric Frobenius cycle of an unramified field

This is the finite field-extension step for the periodic correction in `ReferenceCyclicPeriod`, in the reference calculation motivated by Mœglin–Waldspurger I.6.3 (13), p. 164. Let \(p\) satisfy `IsWeilProjection` and let \(E\) be the field of a `PrimeDescent.UnramifiedStage` of degree \(n\). Write \(\phi\) for the chosen geometric Frobenius lift in the Weil group.

The projection has dense range by transport from the canonical local Weil group. Every element of degree zero acts trivially on \(E\), since the field lies in the inertia fixed field. Removing the power of \(\phi\) determined by the integral degree therefore computes the restriction of \(p(w)\) to \(E\) as the same power of the restriction of \(p(\phi)\). The finite Galois group is discrete, so density and surjectivity of restriction show that these powers exhaust it.

`cyclic` uses this generator and the degree to identify the finite Galois group with the integers modulo \(n\). The coordinate sends the chosen geometric lift to one. In `finite_degree` the integer representative of this coordinate gives a locally constant extension of the degree remainder to the Galois group. In `prod_cycle` the equivalence with the first \(n\) indices changes a product over powers of the lift into a product over all automorphisms, for any commutative monoid of values.
