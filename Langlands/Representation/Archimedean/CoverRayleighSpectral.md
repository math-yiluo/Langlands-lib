# Spectral properties of the compact Frobenius test

Let $j$ include the compact-finite smooth module into the representation
Hilbert space, $L$ be the compact Frobenius test and $T$ its normal operator.
For the positive Rayleigh Laplacian $\Delta$, `rayleighPencil` is the complex
linear endomorphism $a\Delta+tT$ for real $a,t$.

The spectral and range results use a minimal parabolic, inner type and an
adapted orthonormal Lie basis. The Haar measure on the lifted maximal compact
is normalized. The representation and the Jacquet eigenquotient are as in
`CoverRayleighTest`.

* The test is injective by `ContinuousMap.toLp_injective` and injectivity of
  the compact-finite Frobenius embedding. Equivariance of that embedding and
  its adjoint implies that $T$ commutes with the compact action.
* `exists_coverRayleighLaplacian_stable` gives local finiteness of $\Delta$.
  The infinitesimal operators multiplied by $i$ are symmetric, so their sum
  of squares is symmetric. Equip the module with the inner product induced by
  $j$ and apply `LocallyFiniteSymmetric.exists_finset_sum_proj`. This proves
  `hasEigenExpansion_coverRayleighSystem` over the underlying real space.
* The same stability result gives $T\Delta=\Delta T$. Transferring $T$ across
  the identity $\langle jTu,jv\rangle=\langle Lu,Lv\rangle$ shows symmetry of
  $\Delta$ in the test pairing.
* For positive $a,t$, the real pairing of $j(a\Delta+tT)u$ with $ju$ is
  the sum of $a$ times the derivative energy and $t\|Lu\|^2$. Thus the pencil
  is injective. Every vector lies in a finite-dimensional space preserved by
  both summands. Injectivity there implies surjectivity there, proving
  `rayleighPencil_surjective`. Density of the image of $j$ gives
  `denseRange_rayleighPencil`.
