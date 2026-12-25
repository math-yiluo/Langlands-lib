# Proof of the ordinary specialization

The module `Langlands.Stabilization.Local.WeightedReal.OrdinarySpecializationProof`
proves `OrdinarySpecializationStatement` of the module
`OrdinarySpecialization` as the theorem `ordinarySpecialization`.

## The identity automorphism

- `rationalPoints_mapEquiv_refl`: the map of real points induced by the
  identity automorphism `Iso.refl G` is the identity (composition with the
  identity morphism).
- `rationalTwist_refl` (clause 1): hence `rationalTwist (Iso.refl G)` is
  `TwistedSpace.ordinary (rationalPoints G)`, and `rationalTwist_refl_conj`
  records that its conjugation is `x⁻¹ y x`.
- `realDiscriminantRoot_refl` (clause 2): `adjointAt (Iso.refl G) y` unfolds
  to the inner automorphism `G.innerIso y` (`Iso.refl_trans`), so the
  twisted adjoint differential is the ordinary `Ad(y)` and both
  discriminant roots are the same expression.
- `weightedOrbit_refl_one`: with the identity automorphism and the trivial
  character, `weightedOrbit` is `ordinaryOrbit`. The trivial character is
  trivial on every subgroup, so `weightedOrbit` takes its first branch, whose
  value at the coset of `x` is `1 · f(conj x y) = f(x⁻¹ y x)`.

## The integrals

- `RealJData.perturbedJ_refl_one`: each perturbed term `X.perturbedJ 1 p dg dh f H L`
  equals `X.ordinaryTerm p dg dh f H L`, by unfolding both, rewriting the
  discriminant factor with `realDiscriminantRoot_refl` and the integrand
  with `weightedOrbit_refl_one`.
- Clause 3: `weightedJ X 1 p dg dh f` and `arthurJ X 1 p dg dh f` are the
  limits of the MW and the Arthur perturbation sums; the two sums agree
  term by term with the ordinary sums by `RealJData.perturbedJ_refl_one`, so
  the limits are the stated ones.
- Clause 4: `equisingularJ A dV C h m 1 f` unfolds to the discriminant
  factor times the integral of `equisingularDensity`; the same two rewrites
  turn it into the ordinary expression.
