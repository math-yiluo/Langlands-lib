# Compact Cartans under ambient conjugation

Let `S = R.identityComponent` and let `a` be an element of the ambient group.
`identityComponentConjCartan` maps a Lie subalgebra `t` of `Lie(G⁰)` by the
restricted adjoint action. `identityComponentCartanConjEquiv` restricts the
adjoint action to this map, and `identityComponentCartanConjForms` transports
forms by precomposition with the inverse of that equivalence.

The image of a compact Cartan under an ambient compact element is compact.
The Cartan condition is invariant under Lie equivalence. Membership in the
compact Lie algebra is the equation `X† = −X`, which adjoint action by an
element of the maximal compact subgroup preserves and reflects.

The root-space correspondence follows by applying the complexified adjoint
equivalence to `[1 ⊗ X, Y] = α(X) Y`. The compactness test for a root is also
invariant under a compact conjugation because the complex compact Lie algebra
is spanned by the images of its real vectors. The trace form is invariant
under conjugation, so the Cartan equivalence maps the trace-dual vectors
defining the root pairing.

These are consequences of the ambient conjugation identities and the
definitions in `HarishChandraParameter`. The trace calculation uses
`traceForm_adjoint` from `CartanConjugationParameters`.
