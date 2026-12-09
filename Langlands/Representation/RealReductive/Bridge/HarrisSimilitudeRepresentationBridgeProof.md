# Proof of the Harris similitude representation clause

`harrisSimilitudeRepresentationBridge` proves the three parts of
`HarrisSimilitudeRepresentationBridge`. The admissibility transfer twists compact
types by the positive-scalar character. The Hilbert realization uses a central
eigenvector constructed in a finite-dimensional intertwiner space and an isometric
model of the separable Hilbert space in the required universe.

For the Harish-Chandra space, the split-centre character transfers admissibility to
the Cartan fixed subgroup and identifies the two finite parts by
`finitePart_harrisSimilitude_eq`. The Lie action `compactFiniteLieAction` and its
curve formula give the strong derivatives of Cartan-finite vectors, with values in
the same finite part. Iterating shows that every Cartan-finite vector is in
`smoothVectorsFrechet`. Thus the Harish-Chandra space equals the Cartan-finite part.

The restriction of the group action and `compactFiniteLieAction` form a
Harish-Chandra module by `HarishChandraPair.isGKModule_continuousFinite`. Its
derivative hypothesis follows from `hasDerivAt_compactFiniteLieAction`. For adjoint
covariance on real generators, differentiate conjugation of the exponential curve
by an element of the Cartan fixed subgroup and use uniqueness of derivatives.
Complex linearity extends the identity to the complexified Lie algebra.

The Harris differentiation condition and `harrisSimilitude_exp_eq_pointsExp`
identify the two orbit curves for each real Lie algebra element. Their derivatives
coincide, giving the equality of the two Lie actions on `1 ⊗ X`. Additivity and
complex linearity give the equality on all of `D.complexLieAlgebra`.

The general equality without a split-centre hypothesis would imply the Hilbert
invariant subspace conjecture. If a bounded operator `T` on an infinite-dimensional
complex Hilbert space had no nontrivial closed invariant subspace, the action
`g ↦ exp((log √|ν(g)|) T)` would be irreducible, since differentiating this
one-parameter action preserves any closed invariant subspace. The positive scalars
in `K∞` see all real parameters, so a nonzero finite-dimensional `K∞`-invariant
subspace would be `T`-invariant and yield an eigenvector. The `K∞`-finite space is
therefore zero, so the intertwiner spaces are zero and the Harris module and its
differentiation conditions hold on the zero space. On `K` the action is trivial,
and every vector has a smooth orbit, so the Harish-Chandra space is the full
Hilbert space. An unconditional equality would rule out such a `T`.
