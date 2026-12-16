# Differentials and scalar multiplication on affine Lie schemes

`Langlands.GroupScheme.Lie.vectorMap_spec` proves
[`VectorMapStatement`](VectorMap.md) for affine group schemes over the
spectrum of any commutative ring $R$. The argument uses the representation
of the dual-number kernel by the [affine Lie scheme](VectorScheme.md) and
the [linear maps on these kernels](KernelTargetMaps.md). It requires no
smoothness or finiteness hypotheses.

## Specialization of the universal vector

Write $S_G$ for `functionAlgebra G` and $u_G$ for `universalVector G`.
By definition, evaluating functions at $u_G$ gives the identity algebra map
of $S_G$. Applying `algSpec` gives the identity of `vectorScheme G`.
This proves `vectorPoints_universalVector`. In `vectorScheme_hom_ext`,
two morphisms out of the Lie scheme agree if they agree after precomposition
with every affine point, since one can take the point $u_G$ itself.

For an $R$-algebra $A$, let $x$ be a dual-number tangent vector of $G$
over $A$ and let $e_x : S_G \to A$ be its evaluation map. Suppose $y$ is a
tangent vector of $H$ over $S_G$. By
[`vectorPoints_naturality`](VectorSchemeProof.md), composing the scheme
point of $x$ with that of $y$ gives the point obtained by changing the
coefficients of $y$ along $e_x$. This is
`vectorPoints_comp_vectorPoints`. Taking $H=G$ and $y=u_G$ gives the
original point of $x$. Injectivity of `vectorPoints G A` then identifies
the specialized vector with $x$ in `lieKernelMapLinear_universalVector`.

## The two point formulas

For $c\in R$, write $c_A$ for its image in $A$. For a group scheme
homomorphism $f:G\to H$, write $\mathrm{d}f_A$ for `targetMapLinear f A`.

* `vectorPoints_vectorScale` specializes $c_{S_G}u_G$.
  The coefficient map on kernels is semilinear, and $e_x$ is an
  $R$-algebra map, so the result is $c_A x$.
* `vectorPoints_vectorMap` specializes $\mathrm{d}f_{S_G}(u_G)$.
  By `lieKernelTargetLinear_map`, changing
  coefficients commutes with the differential, giving $\mathrm{d}f_A(x)$.

The remaining equalities follow by testing on affine points.
Postcomposition of dual-number points respects identities and composition
by the category laws. Linearity of `targetMapLinear` makes the differential
commute with scaling. Finally, the module laws give $1x=x$ and
$(ab)_A x=a_A(b_A x)$, so the composite for the product acts first by $b$
and then by $a$.
