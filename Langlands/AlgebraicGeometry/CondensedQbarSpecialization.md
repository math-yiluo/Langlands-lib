# Specialization on geometric fibres with condensed coefficients

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 7.7.5
(p. 130), uses a specialization map on a Tate module sheaf. This module
isolates the construction on general module objects for the condensed
pro-étale realization. Compatibility with a specific pairing on the Tate
module is a further assertion.

Let \(\ell\) be prime and \(X\) a scheme with Noetherian underlying
space. For \(x\in X\) take the point \(\Phi_x\) of its pro-étale site
defined by the chosen algebraic closure of \(\kappa(x)\). Write \(F_x\)
for the geometric fibre functor on the internal modules over the condensed
\(\overline{\mathbf Q}_\ell\) coefficient ring. Its values are ordinary
\(\overline{\mathbf Q}_\ell\)-modules.

For \(a\in\Phi_x(U)\), `condensedQbarGerm` sends a section over \(U\)
to the underlying additive group of \(F_x(M)\). Apply the unit for
geometric pullback of the underlying sheaf, restrict along the section
of the base change of \(U\) given by \(a\), and use the comparison
`geometricFiberForgetIso`. This last isomorphism uses the underlying
sheaf comparison for module pullback and the description of geometric
field evaluation after forgetting the scalar action.

`CondensedQbarSpecializationStatement` asserts the following.

* Every element of any \(F_x(M)\) is represented by one such germ.
* Each site point morphism \(f:\Phi_s\to\Phi_t\) gives a unique natural
  linear transformation \(F_t\to F_s\) taking the germ of \(m\) at \(a\)
  to the germ of the same section at \(f_U(a)\). Here the point category
  uses the opposite direction on the functors of lifts.
* If \(t\) lies in the closure of \(\{s\}\), such a point morphism and
  transformation exist.

The direction is from the fibre at the special point to the fibre at
the more general point. Uniqueness refers to a fixed \(f\).
