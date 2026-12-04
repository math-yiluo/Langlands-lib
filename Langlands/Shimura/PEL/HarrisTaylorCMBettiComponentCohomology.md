# Betti cohomology on the finite union of Harris components

The supplied chart homeomorphism makes each component inclusion open and closed. The actual Betti sheaf is the product of the component coefficient sheaves pushed forward along these inclusions. Ordinary cohomology is additive, hence preserves this finite product. The pushforward comparison for an open and closed subspace computes each summand in the product by ordinary cohomology on the corresponding component. `ModuleCat.piIsoPi` identifies the result with the product of the underlying modules over the original coefficient field.

This is the finite disjoint-union passage for the double quotients in Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed p. 92.
