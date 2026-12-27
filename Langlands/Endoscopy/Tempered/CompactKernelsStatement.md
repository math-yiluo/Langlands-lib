# Fixing the source kernel before choosing the endoscopic group

`Langlands.Endoscopy.Tempered.CompactKernelsStatement` is conditional on
`LieKernel.OrdinaryPairingsStatement` and `LieKernel.KernelExistenceStatement`.
It works over a nonarchimedean local field of characteristic zero, with
the field and the algebraic closure in `Type`. All groups are affine and
locally of finite type. Fix the additive character throughout.

1. For a connected reductive group \(G\), an invariant pairing on its Lie
   algebra and an ambient Haar measure, there is a unique kernel satisfying
   `IsKernel` with this pairing and Haar measure and with regular stabilizer
   Haar measures of volume one on the largest compact open subgroups.
2. Take any such normalized kernel \(P\) on \(G\). For an ordinary context
   with connected reductive inner form \(S\) and endoscopic group \(H\)
   satisfying `CarriesRoots`, prescribe Haar measures on \(S\) and \(H\).
   There exist kernels \(R,Q\) for these measures with the same compact
   normalization and with `C.Compatible P R Q`. This includes the
   comparisons for images in \(S\) without a lift to \(G\).

This is a derived step toward using Fourier orbital kernels in the
character expansion argument of AGIKMS, Appendix D.4, pp. 188–189.
The kernel on \(G\) can be kept fixed for multiple comparisons. Compact
normalization is imposed on the stabilizer groups. Self-duality on the
additive Cartans remains a separate convention in the Fourier theory.
