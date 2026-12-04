# Closed equalizers on locally noetherian Picard charts

`semistablePicardIdentityClosedEqualizer` works with a semistable curve
`f : X ⟶ Spec R` over a noetherian ring `R`, a subfunctor `A` of the relative
Picard functor satisfying `IsPicardFibreIdentity`, and smooth
representatives of the Picard functors restricted to all field points of the
base. Let `T` be a locally noetherian scheme over `Spec R`, and let `x` and `y`
be relative Picard classes over `T` whose quotient `x * y⁻¹` belongs to `A`.
Then every monomorphism `p : E ⟶ T` that represents the equalizer of `x` and
`y` is a closed immersion.

The membership condition on the quotient is what supplies degree zero on every
component of the field fibres, which the triviality locus requires.

The quotient of the two classes is locally represented by actual line bundles
in the fppf topology. The members of the covering family are locally of finite
presentation over the locally noetherian test scheme, hence locally noetherian.
On each member the restricted quotient still belongs to `A`, so the closed
triviality locus of its bundle is available. That locus and the pullback of the
given monomorphic equalizer represent the same factorization condition. Their
isomorphism gives a closed immersion after base change. Closed immersions
descend along the fppf covering.
