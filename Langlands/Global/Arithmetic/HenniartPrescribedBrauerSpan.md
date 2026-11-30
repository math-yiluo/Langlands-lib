# Covering the Brauer span of a prescribed finite bound

`Langlands.LocalFactor.CommonClosure.realizeExact_includeUnitary_mem_of_induced`
fixes a finite Galois
extension `B` of a p-adic field `K` in the chosen algebraic closure. Its Weil
subgroup lies in the closed factoring kernel of a finite Galois-group map
`q`. After a topological Weil-group isomorphism from `W_K` to `W_F`, the
theorem places the exact realization of the unitary `q`-factoring lattice in a
given submodule of the exact Grothendieck group of continuous complex
representations of `W_K`. Coverage reduces to
transported inductions of modulus-one characters from the Weil subgroups
corresponding to subextensions of `B`.

`realizeExact_includeUnitary_mem_map_span` places the transported classes in
the span of induced characters trivial on the transported kernel. Every
subgroup in this span contains the Weil subgroup of `B` after transport.
`exists_extension_eq` identifies its pullback with the Weil subgroup of a
subfield of `B` by the Galois correspondence. A character trivial on the
intersection with an open normal subgroup of finite index has modulus one.
The supplied coverage of each induction then extends to the integral span.

This is the finite-quotient Brauer step of Henniart (2000), §3.7, p. 451,
with a prescribed bound. Henniart takes integral combinations of inductions
from intermediate Weil groups and applies the globalization to each generator.
The retained original `henniart-2000-simple-proof` has SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
[Transported factoring span](../../LocalFactor/CommonClosureFactoringBrauer.md)
