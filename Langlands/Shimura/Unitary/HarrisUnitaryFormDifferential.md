# The exterior derivative of invariant forms and the Chevalley–Eilenberg differential

`chevalleyEilenbergDifferential_harrisFormCochain` proves that `harrisFormCochain`, which
sends an invariant form \(\alpha\) on the negative-line ball to an alternating map on the
complexified Lie algebra, intertwines the exterior derivative with the Chevalley–Eilenberg
differential. The differential is that of the
diagonal Lie action `lieTensorRepresentation (harrisUnitarySmoothLieAction Δ) ξ` on
\(C^\infty(\Delta\backslash G)\otimes W\). The Chevalley–Eilenberg differential of the cochain
of \(\alpha\) is the cochain of the exterior derivative `formDerivative α`, provided this
derivative is again an invariant form. This is the compatibility of the comparison map with
the differentials in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, VII.2.4 (4) and VII.2.5, printed p. 141.

## The proof

On ambient matrix tuples, the orbit pullback of \(\alpha\) is a smooth form near every tuple
whose orbit lies in the ball. Mathlib's `extDeriv_pullback` moves the exterior derivative
through the pullback. The frame pullback evaluates forms on the linear vector fields
\(a\mapsto ay_k\), and their Lie brackets are \(a\mapsto a(y_iy_j-y_jy_i)\).
`extDeriv_apply_linearVectorField` from `Langlands.Analysis.LinearVectorFieldExtDeriv` then
gives `harrisFramePullback_formDerivative`. It writes the frame pullback of \(d\alpha\) at
\(a\) on \(y_0,\dots,y_q\) as the sum of
\((-1)^j D\bigl(b\mapsto\text{frame pullback of }\alpha\text{ at }b\text{ on }(y_k)_{k\neq j}\bigr)(a)(ay_j)\)
and the bracket terms with matrix commutators. The sums are indexed as in the
Chevalley–Eilenberg differential.

For a model tangent \(Y\), the curve \(t\mapsto g\exp(tY)\) has velocity \(gY\) at \(g\). The
derivative of the induced functions along such curves is the diagonal Lie action, by
`hasDerivAt_harrisUnitaryTensorToInduced` from
`Langlands.Shimura.Unitary.HarrisUnitarySmoothInduction`. Hence the derivative terms are the
Lie action on the cochain (`harrisUnitaryTensorToInduced_lie_harrisFormCochain`). The bracket
terms are the cochain evaluated on brackets, since the bracket of `HarrisUnitaryLieAlgebra` is
the matrix commutator.

Both sides of the identity are complex alternating maps. The Chevalley–Eilenberg differential
is alternating by `chevalleyEilenbergAlternating` (`coe_chevalleyEilenbergAlternating`), so by
`alternating_ext` it suffices to compare them on tuples from the real form. Tensors are
compared through the scalar coefficients of their induced functions at every group point
(`harrisUnitaryTensorToInduced_ext_dual`). The retained source is
`borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
