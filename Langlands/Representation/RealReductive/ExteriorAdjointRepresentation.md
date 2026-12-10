# The group action on the complex adjoint exterior powers

Let \(L=\mathfrak g_{\mathbb C}\) be the complex Lie algebra of the real
reductive group \(R\). In degree \(q\), `RealReductiveGroup.exteriorAdjoint`
acts on \(\bigwedge^q_{\mathbb C} L\) by applying the complex adjoint operator to
each vector of a simple wedge. The identity and composition laws for the
exterior power give a group representation. `exteriorAdjoint_lie` lifts
preservation of the Lie bracket to covariance for `exteriorAdjointLieHom`.

The coefficient continuity proof expands a simple wedge in a finite basis of
\(L\). Each coefficient is a finite sum of products of adjoint coefficients,
which are continuous by `continuous_apply_complexAdjoint`. Simple wedges span
the exterior power, so linearity gives continuity for every vector.

`hasDerivAt_exteriorAdjoint_exp_coefficient` computes the derivative at zero
along \(t\mapsto\exp(tX)\), for \(X\) in the real Lie algebra. The adjoint action
along this curve is the exponential of \(t\,\operatorname{ad}(1\otimes X)\).
Differentiation in a matrix basis gives the adjoint coefficient derivative,
and `hasDerivAt_exteriorPower_map` lifts it to the exterior derivation.
For compact tangent curves the same lifting lemma applies to the compatible
pair's adjoint derivative. Together with finite dimensionality, continuity,
and covariance, this proves `isGKModule_exteriorAdjoint` for the restriction
to the maximal compact subgroup.
