# Evaluation at one without compact Cartans

The proof uses the split case of the comparison in Wallach, *Real Reductive Groups I*, §§7.6.1–9, printed pp. 254–259. For a connected group of inner type with full zero group and no compact Cartan, choose a Weyl family. Every representative has positive split rank. Choose Haar measure on the zero group and compatible Cartan and quotient measures.

Use the constant weight one in `exists_quadraticWeylFormula`. This localizes the Weyl formula in invariant exponential coordinates with a single cutoff and fixes the measures for the entire argument. Approximate the given Schwartz function by compactly supported Schwartz functions in the mixed seminorms, with convergence also at the identity. The localized identity for the approximants and the Cartan error estimates then give a quadratic comparison.

Every Cartan term for the limiting function is zero by vanishing of the split orbital integrals on regular elements and the discriminant factor at singular elements. In `QuadraticWeylFormula.zero_of_split`, stationary phase on the Lie algebra and the dilation estimate for the Cartan errors give a nonzero constant times the value at one as the limit of the normalized, differenced Cartan sum. This sum is zero, so the value at one is zero. No compact support assumption remains on the original function.
