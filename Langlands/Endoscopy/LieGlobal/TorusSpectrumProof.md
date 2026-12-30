# The centralizer action on rational tangents

`torusSpectrum` first lifts each $Y$ with $[X,Y]=0$ to the Lie algebra
of $C$. This uses `Lie.mem_elementCentralizerLie_of_lie_eq_zero` and
the tangent image criterion for a represented subgroup. Map the lift
to a tangent vector $t$ of $A$. Differentiating the equality of the
restricted representations and applying
`Lie.adjointDifferentialLieHom_apply_bracket` gives

$$
 d\rho(t)e(Z)=e([Y,Z])
$$

for the coordinate equivalence $e$ and every $Z$.

Apply this to $Y=X$. For a torus, `semisimple_torus_action` extends
scalars to an algebraic closure, where the torus splits.
`Lie.isSemisimpleElement_of_isSplitTorus` gives semisimplicity there.
The base change and naturality identities for tangent matrices,
together with `Lie.coordinateTensorEquiv_baseChange`, identify the
operator there with the scalar extension of the original operator.
Semisimplicity descends by `Langlands.Algebra.isSemisimple_of_baseChange`.
Transport through $e$ proves semisimplicity of $\operatorname{ad} X$.

For any commuting $Y$, a rational eigenvector maps under $e$ to a
nonzero eigenvector for $d\rho(t)$ with the same eigenvalue. Apply
`IsAnisotropic.tangentMatrix_eigenvalue_eq_zero` to the identity
inclusion of the anisotropic torus to conclude.
