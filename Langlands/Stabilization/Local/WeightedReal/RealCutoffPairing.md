# The real pairing on almost compact tests

The module `Langlands.Stabilization.Local.WeightedReal.RealCutoffPairing`
states `RealCutoffPairingStatement`: the pairing of the real weighted
orbital integrals `weightedJ` between `D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*` and
`C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))` (the statement `RealOrbitalPairingStatement`)
extends to the almost compactly supported tests `C_ac^∞(G̃(ℝ))` of MW
V.1.2, continuously in the test and independently of the height cutoff near
the projected support. This is the form in which MW V.1.3 uses the weighted
orbital integrals on almost compact tests.

## Setting

The data are those of `RealOrbitalPairingStatement` (module
`Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing`):

- `G`, `M` are affine group schemes of finite type over `ℝ` with
  automorphisms `θ`, `τ` and a Levi chart `D : LeviChart θ τ`; the twisted
  space `M̃(ℝ)` is `rationalTwist τ`.
- `X : RealJData D R a` holds the data of `weightedJ` (module
  `Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral`), with
  neutral centralizers `X.neutral p`.
- `w : rationalPoints G →* ℂˣ` is the character `ω`, and
  `leviCharacter D w = ω ∘ j` its restriction to `M(ℝ)`.
- The ambient tests are `ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)`
  for a smooth manifold structure on `G(ℝ)` modelled on `V`; the Levi tests
  are the smooth compactly supported tests on `M(ℝ)` for a smooth manifold
  structure modelled on `W`.
- `hint` is the absolute convergence of the orbital integrals of Levi tests;
  `O t` is the orbital form `orbitalForm` of the orbital datum `t`, and
  `orbitalSpan O` is `D_orb(M̃(ℝ), ω)`, a space of linear forms on the Levi
  tests.

In addition:

- `χ : Fin n → {c // characterRestrict θ.hom c = c}` is a family of
  `θ`-invariant rational characters of `G` and `v : Fin n → ℝ`; the height
  `H = realHeight χ v : G(ℝ) → ℝⁿ` (module
  `Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient`) has
  coordinates `log |χ_i(x)|` shifted by `v`. The argument `hH` says that
  `H` is smooth for the given manifold structure on `G(ℝ)`.
- `K : M(ℝ) → ℝⁿ` is `K(y) = H(D.point y)`, the height of the point of the
  twisted space `G̃(ℝ)` given by `y` through the Levi chart. For a linear
  form `δ` on the Levi tests, `K(orbitalTestSupport δ)` is its projected
  support; `orbitalTestSupport` (module
  `Langlands.Stabilization.Local.WeightedReal.OrbitalCutoff`) is the set of
  points every neighbourhood of which carries a test on which `δ` is
  nonzero.
- `almostCompact V (Fin n → ℝ) H` (module
  `Langlands.Stabilization.Local.WeightedReal.AlmostCompact`) is the space
  of functions `f` on `G(ℝ)` such that `(b ∘ H) f` is a smooth compactly
  supported test for every smooth compactly supported `b` on `ℝⁿ`; it
  carries `almostCompactTopology`, induced by all the cutoff maps
  `f ↦ (b ∘ H) f` into the tests with `testTopology`. `includeCompactTest`
  is the inclusion of the compactly supported tests, and
  `cutoffFamily V (Fin n → ℝ) H f b` is the test `(b ∘ H) f`.

## Statement

`RealCutoffPairingStatement X w hint χ v hH` assumes:

1. the five hypotheses of `RealOrbitalPairingStatement`: `ω` is continuous;
   twisted conjugacy classes in `M(ℝ)` are locally closed; conjugation by
   `y` carries `X.neutral p` onto `X.neutral (y⁻¹ p τ(y))`; `X.neutral p`
   has finite index in the full centralizer of `p`; `ElementLaws V X w`;
2. `ModifiedConvergence V X w` (module
   `Langlands.Stabilization.Local.WeightedReal.ElementLaws`): eventual
   absolute integrability and convergence of the modified perturbation
   sums defining `weightedJ`;
3. `OrbitalHeightStatement V X w χ v` (module
   `Langlands.Stabilization.Local.WeightedReal.OrbitalHeight`): `H` is
   continuous and invariant under twisted conjugation, and multiplication of
   the test by `b ∘ H` multiplies the Levi orbital integrals and
   `weightedJ` at `p` by `b(H(D.point p))`;
4. `PerturbationContinuityStatement V X w` (module
   `Langlands.Stabilization.Local.WeightedReal.PerturbationContinuity`):
   a pointwise limit of perturbation sums on the compactly supported tests
   is continuous for `testTopology`;
5. `K` is smooth.

It concludes:

1. for every `δ ∈ D_orb(M̃(ℝ), ω)` the projected support
   `K(orbitalTestSupport δ)` is finite;
2. there is exactly one linear map

   `Ψ : orbitalSpan O ⊗ HaarLine.Dual M(ℝ) → (C_ac^∞(G(ℝ)) ⊗ HaarLine.Mes G(ℝ) → ℂ)`

   such that
   - for all `δ`, `μ ∈ Mes(M(ℝ))*` and `ν ∈ Mes(G(ℝ))`, the linear form
     `f ↦ Ψ(δ ⊗ μ)(f ⊗ ν)` on `C_ac^∞(G(ℝ))` is continuous for
     `almostCompactTopology`;
   - for every orbital datum `t` with point `p`, Haar measure `dm` on
     `M(ℝ)` and Haar measure `dh` on `X.neutral p`, every Haar measure `dg`
     on `G(ℝ)` and every compactly supported test `f`,
     `Ψ(O_t ⊗ dm*)(f ⊗ dg) = weightedJ X w p dg dh f`, where `f` is viewed
     in `C_ac^∞` by `includeCompactTest`;
   - for every smooth compactly supported `b` on `ℝⁿ` equal to `1` on a
     neighbourhood of each point of `K(orbitalTestSupport δ)` and every
     `f ∈ C_ac^∞(G(ℝ))`, `Ψ(δ ⊗ μ)(f ⊗ ν) = Ψ(δ ⊗ μ)((b ∘ H) f ⊗ ν)`.

By the second clause and the third, `Ψ(δ ⊗ μ)(f ⊗ ν)` is the value of the
pairing of `RealOrbitalPairingStatement` at the compactly supported test
`(b ∘ H) f`.

## Relation to the abstract cutoff statement

`OrbitalCutoffStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalCutoff`) is the same
extension at fixed Haar coordinates, for an arbitrary family of linear
forms `O_t` on the tests of a manifold `Y`, a linear map `J` from their
span to linear forms on the tests of a manifold `X`, and smooth heights
`K : Y → A`, `H : X → A`. Its hypotheses are that `O_t` and `J(O_t)` are
multiplied by the same scalar `b(h(t))` under multiplication of the test by
the pulled-back cutoff, and that each `J(O_t)` is continuous. Here
`Y = M(ℝ)`, `X = G(ℝ)`, `A = ℝⁿ`, `h(t) = K(p)` for the point `p` of `t`,
and, for fixed `μ` and `ν`, `J(δ)(f) = Φ(δ ⊗ μ)(f ⊗ ν)` for the pairing
`Φ` of `RealOrbitalPairingStatement`. Hypothesis 3 gives the
multiplication laws; hypotheses 2 and 4 give the continuity of
`f ↦ weightedJ X w p dg dh f`, since the Haar lines are one-dimensional and
`J(O_t)` is a multiple of this form.

## Mathematical origin

MW V.1.2 (Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, printed pp. 468–469) defines the space `C_ac^∞(G̃(ℝ))` of
almost compactly supported functions relative to the height `H_G̃`, with
the topology induced by the cutoff maps `f ↦ (b ∘ H_G̃) f`. MW V.1.3
(printed p. 474) extends the weighted orbital integrals `J^{G̃}_{M̃}(γ, f)`,
for `γ ∈ D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*`, to
`f ∈ C_ac^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))` by `J(γ, f) = J(γ, f (b ∘ H_G̃))` for every
`b ∈ C_c^∞(A_G̃)` equal to `1` on a neighbourhood of the image under `H_G̃`
of the support of `γ`; this image is finite because `γ` is supported on
finitely many classes and `H_G̃` is constant on classes. MW deduce the
continuity of `f ↦ J(γ, f)` on `C_ac^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))` from Arthur's
description of the weighted orbital integral of an element by a measure on
its orbit absolutely continuous with respect to the Haar measure. In the
statement, `ℝⁿ` with the coordinates `χ` plays the role of `A_G̃`, and the
continuity on compactly supported tests is the hypothesis
`PerturbationContinuityStatement` applied to the limit formula defining
`weightedJ`. The statement makes the extension explicit for the real
integral `weightedJ`.
