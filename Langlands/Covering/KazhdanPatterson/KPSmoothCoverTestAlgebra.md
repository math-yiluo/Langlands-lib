# Smooth functions and local tests on an adelic cover

`Langlands.Covering.CentralCover.smoothCoverAlgebra π` consists of the complex
functions satisfying `IsSmoothFunction π`, with pointwise operations. This
construction uses the slice and level conditions in `CentralCoverAutomorphicForms`.
For sums and products the right levels can be intersected, since the intersection
of two neighbourhoods of the identity is a neighbourhood. The archimedean
slices add or multiply on a common neighbourhood, with smoothness of products
provided by `mul_mem_infinitePlotSmoothFunctions`. A constant has the kernel of
the archimedean projection as a right level.

Suppose that the adelic projection is a finite central covering and the base
group scheme is smooth of relative dimension $d$. For $U$ a neighbourhood of $x$,
`exists_smoothCoverAlgebra_local` gives a nonnegative compactly supported real
function, smooth after complexification, nonzero at $x$ and with topological
support in $U$. Indeed, choose identity neighbourhoods $V,W$ with
$xV^{-1}W\subset U$. The integral-one test of `exists_normalizedCoverTestFunction`
supported in $V\cap W$ is nonzero at some $t\in V$. Precompose it with left
multiplication by $t x^{-1}$. This preserves smoothness and compact support and
places the support inside $x t^{-1} W$. Taking the complement of a finite set
avoiding $x$ gives `exists_smoothCoverAlgebra_avoid` by Hausdorffness.
