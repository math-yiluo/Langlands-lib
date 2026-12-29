# Matching kernels from ordinary geometry

This reduction supplies the common kernel used for Lie algebra test transfer in the ordinary case of AGIKMS, Appendix D.3. Work over a nonarchimedean local field of characteristic zero with a fixed algebraic closure. Assume the ordinary context carries roots, the geometric diagram and relative transfer factor conditions, and compatibility of the three kernels. Assume both the ordinary comparison from the source to the target and the identity comparison on the target, together with Howe finiteness and the orbital integral bound in `OrbitalHoweStatement` and `OrbitalBoundStatement`.

Choose a homeomorphism on the source and an additive homeomorphism on the target for the testing coordinates. Take distributions whose evaluations are the ordinary row sums in those coordinates and transforms which pull back to the respective Fourier transforms.

Then `KernelMatching` holds with scalar $\gamma_P/\gamma_Q$. This includes the common Fourier row expansion, target patches, and row bounds. For each pair of tests, equality on all distribution rows is equivalent to `OrdinaryMatches` for the pulled back tests. The assertion requires no separate compact bound for the Fourier kernel in its second variable.
