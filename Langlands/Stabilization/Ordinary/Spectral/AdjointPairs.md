# Trace interpolation with involuted middle kernels

For the level characters of Arthur, *A stable trace formula I*, §3, pp. 38–39, and the finite transfer rows of §6, pp. 88–89, (6.6), it is useful to separate the compact type condition from closure under left translations. This module proves a test-space lemma for that purpose.

Let $k_i$ be the kernels of a family of `LevelKernel`s at a fixed level with measures $m$. Define `middle` by $b_i(x)=\overline{k_i(x^{-1})}$. The space `adjointPairs` is spanned by the projected tests
$$
  (K_i).\mathrm{test}(b_j),\qquad
  \text{obtained from } k_i*b_j*b_i .
$$
Assume `KernelAlgebra` and `KernelAlgebra.Translated` for the $b_i$. Thus the span of the middle functions separates points, is nonzero at the identity, and is closed under products, conjugation and left translation. Only the $k_i$ have to meet the outer kernel requirements, including finite rank and the lift through the central projection. Involution exchanges left and right translations, so this distinction allows different compact type conditions on the two sides.

* `detects_outer` applies detection to the middle family. Since the measures on the domain are invariant under inversion by the `LevelKernel` hypothesis, $\pi(b_i)=\pi(k_i)^*$. A nonzero middle operator gives a nonzero outer operator at the same index.
* `match_adjoint` fixes $i$ and a finite list of representations. By `LevelKernel.same`, a compression test acts as a projected test with some middle kernel. `KernelAlgebra.match_operators` reproduces its compressed operators using a single element of the span of the $b_j$. The linear map of middle functions to the prescribed tuple of compressed operators sends each generator into the image of `adjointPairs` under the level actions. Submodule inclusion therefore places the entire tuple in that image. No linear section of the global lifting map is required.
* `interpolate_adjoint` assumes traceability at every level class. For a chosen $\pi$ select a detecting outer kernel, whose range at $\pi$ has positive dimension $n$. Use `LevelKernel.interpolate` to prescribe $a(\pi)I/n$ there and zero at the other classes in the list. After matching the compressed operators, `MatrixCompression.ordinary` gives the desired trace at $\pi$ and zero at the others. Summing over the finite list realizes the function $a$ there.

The construction leaves existence of the level kernels and transfer on these tests as separate hypotheses.
