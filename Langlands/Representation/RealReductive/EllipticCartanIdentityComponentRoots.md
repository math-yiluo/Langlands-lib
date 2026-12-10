# Elliptic Cartan roots and denominator factors on the identity component

The Lie algebra of the identity component is the same Lie algebra. The
identification `identityComponentLieAlgEquiv` therefore extends to a complex
Lie algebra equivalence by tensoring with \(\mathbb C\). On pure tensors it
preserves the adjoint action, and it carries each root space to the one
defined by the corresponding root form.

For the passage from \(G\) to \(({}^0G)^0\), the equivalence on roots combines
this identification with `zeroCartanRootRestriction`. The inverse extends
a root by zero on the split central Lie algebra via `zeroCartanProjection`.
The split central Lie algebra acts trivially in the adjoint representation,
which explains why this restriction determines every root.

The product comparison uses `eq_cartanRootCharacter_of_rootSpace` after
transporting the action from the identity component to \({}^0G\). For each
positive root, the scalar on its negative-root space is the inverse of the
original root character. Reindexing by the root restriction gives equality
of the product factors in the Weyl denominator of `InvariantIntegral` and
the compact Cartan character formula. This is the denominator factor
\(\prod_{\alpha>0}(1-\xi_\alpha^{-1})\) in Knapp, *Representation Theory of
Semisimple Groups* (1986), §X.3, p. 349.
