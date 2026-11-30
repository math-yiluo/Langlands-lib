# Monodromy-fixed rational Tate vectors from fixed torsion points

Let `A` be an abelian scheme over `S` and `s : Spec Ω ⟶ S` a field-valued point such that
every finite étale cover of `S` has finite fibre at `s` (`hfin`). Let `FundamentalGroup s
hfin` be the étale fundamental group at `s`, the automorphism group of the finite étale
fibre functor at `s` (module `Langlands.AlgebraicGeometry.FiniteEtale.Definitions`). The
module `Langlands.AbelianScheme.Tate.FixedPointHomPrimeAdic` describes the subspace of the
rational prime-adic Tate module at `s` fixed by this group. Under the hypotheses stated
below, this fixed subspace is the range of the rational Tate map induced by an injective
homomorphism of point groups.

## Contents

- `Tate.PrimeAdic.rationalFixed s hfin htor A p hu` is the submodule
  `⨅ g, ker (ρ g - 1)` of `Rational A (Over.mk s) p`, where `ρ` is
  `rationalMonodromyRepresentation s hfin htor A p hu`. This is exactly the submodule
  written in `StrictHenselianInertiaInvariantTateStatement`. `mem_rationalFixed`: a vector
  lies in it exactly when `rationalMonodromy` fixes it for every `g`.
- `range_rationalPointMap_eq_rationalFixed`. Let `φ : (T ⟶ G.X) →* (Over.mk s ⟶ A.X)` be
  an injective homomorphism from the points of any commutative group scheme `G`. Suppose
  that, for every `n`, a `p^n`-torsion point `y` of `A` at `s` is fixed by all
  `levelMonodromy … (p^n) … g` exactly when `y` is in the image of `φ`. Then the range of
  `rationalPointMap p φ` is `rationalFixed`.
- `rationalFixedEquiv`: under the same hypotheses, `rationalFixed` is linearly isomorphic to
  `GroupScheme.Tate.PrimeAdic.Rational G T p`. The equivalence is the inverse of the
  rational Tate map of `φ`, corestricted to its range.

## Proof

The integral monodromy acts coordinatewise through `levelMonodromy`
(`evaluation_monodromyMap` in `Langlands.AbelianScheme.Tate.PrimeMonodromy`). So, by the
hypothesis and `mem_range_pointMap`, an integral vector is fixed by every `g` exactly when
it lies in the range of `pointMap p φ`. Vectors in the range of the rational map are fixed:
the case `a ⊗ x` follows from `rationalMonodromyMap_tmul`, and sums follow by additivity.
Conversely, let `v` be a fixed rational vector. By
`GroupScheme.Tate.PrimeAdic.exists_prime_pow_nsmul_mem_integralImage`, some `p^k • v` is
the image `toRational y` of an integral vector `y`. Then `y` is fixed, because
`toRational` is injective and commutes with the monodromy (`toRational_monodromy`). So
`y = pointMap p φ x` for some `x`, and `v` is the image of `(p^k)⁻¹ ⊗ x`.

## Provenance

This is internal infrastructure. SGA 7 I, Exposé IX, Proposition 2.2.5 identifies the
integral inertia invariants `T_ℓ(A(K̄))^I` with the fixed part `T_ℓ(A_K)^f`. It does so by
passing to the projective limit in the relation (2.2.5.1) `(ₘA)^f(K̄) = (ₘA(K̄))^I` for the
integers `m = ℓ^ν`. The source works throughout with integral Tate modules. The passage to
rational Tate modules carried out in this module is a step of the pointwise proof in
`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof`, not of the source.
Source: Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, Proposition 2.2.5.
