# Infinite slices of projected level kernels

Arthur, *A stable trace formula I*, §3, pp. 38–39, describes the test
functions at a level. The argument here is an auxiliary regularity result
for using these functions in character comparisons such as §6, pp. 88–89,
(6.6).

`KernelRank.archInclusion` takes an infinite adelic point to its components
at the level, using the identity at every finite place. `archValue` is the
product of the infinite factors of a kernel on the level product. Assume
that the level contains all infinite places, that the group scheme is smooth
of the specified relative dimension and that, for each point \(x\) of the
level domain, the function
\[
 a \longmapsto \operatorname{archValue}(\iota(a)x)
\]
is plot smooth on the full infinite group. Here \(\iota\) denotes
`archInclusion`. For an arbitrary compactly supported continuous middle
kernel, `infinite_regular` proves the infinite part of
`LevelRegularity.Regular` for the centrally projected two-sided convolution.
It produces a smooth extension for each \(x\) and proves agreement at
infinite points of height zero.

The proof keeps the original product \(k\) on the full level product. Its
support lies in the product of the compact supports of the local kernels.
With \(q\) the projection onto the infinite components and \(k_f,k_\infty\)
the two partial products, the component identities give
\[
 k(y\iota(a)x)= k_f(yx)\, k_\infty(\iota(q(y)a)x).
\]
Use this with \(y=t^{-1}z\), where \(t\) is the convolution variable and
\(z\) is central. The finite part joins the continuous weight in the
integral. `SliceIntegral.compact` bounds the support in \((z,t)\) locally
uniformly in \(a\), using the compact support of the full product.
`SliceIntegral.smooth` then gives the extension. For height zero,
`right_kernel` identifies the restriction of \(k\) with the final
convolution factor, so `SliceIntegral.on_subgroup` gives the required value.
The smoothness of the initial archimedean product remains a hypothesis.
