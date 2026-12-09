# Differentiated Hilbert representations of the Harris similitude group

Suppose a jointly continuous, irreducible and admissible Hilbert action of
the real similitude group has a positive scalar character and a Lie action
on its Cartan-finite vectors. Assume the Lie action differentiates the
Hilbert action along curves through the identity with a specified
derivative in the ambient algebra.

The finite-vector comparison identifies the two finite-vector submodules.
Conjugating the given Lie action by this identification and composing
with the complex Lie algebra equivalence gives an action on the Harris
finite vectors. The derivative comparison applies both to tangent curves
in the Harris stabilizer and to \(t\mapsto\exp(tX)\). Conjugating the latter
curve and using uniqueness of the derivative yields adjoint covariance
for real Lie algebra elements. Complex linearity gives covariance on the
complexified Lie algebra.

The finite-vector criterion then gives the Harris \((\mathfrak g,K_\infty)\)-module.
The admissibility comparison gives admissibility on \(K_\infty\), and the
Hilbert space and action remain those of the given representation. This
implements the differentiated-action comparison for the real similitude
realization of Kottwitz, *Points on Some Shimura Varieties over Finite
Fields*, §4, pp. 385–386.

`harrisRepresentationOfHilbert` supplies the differentiated action using
`compactFiniteLieAction`. The lemma `hasDerivAt_compactFiniteLieAction`
verifies its derivative along each of the required curves.

If the Hilbert action is unitary on the norm-one group, composing it with
`normOneProjection` gives a unitary action of the full group. Invariant
subspaces of this action are invariant under the original action because the
positive scalars act by scalars. The two actions agree on the Cartan fixed
subgroup, so the unitary admissibility theorem applies to their common
restriction.
