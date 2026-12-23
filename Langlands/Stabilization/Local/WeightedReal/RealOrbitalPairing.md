# The pairing of real weighted orbital integrals on `D_orb ⊗ Mes(M(ℝ))*`

The module `Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing`
states `RealOrbitalPairingStatement`: under the four laws `ElementLaws` of
the real weighted orbital integral `weightedJ` and four conditions on the
orbital side, `weightedJ` defines exactly one linear map from
`D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*` to the linear forms on
`C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))`. This is the form in which MW V.1.3 uses the
weighted orbital integrals.

The module also contains two small declarations used by the statement:

- `RealJData.neutral_le X p`: the neutral centralizer `X.neutral p` lies in
  the full twisted centralizer `(rationalTwist τ).centralizer p` of `p` in
  `M(ℝ)`; it is the second component of `schemeCentralizer` for the
  representing data `X.C p`.
- `leviCharacter D w`: the character `ω_M = ω ∘ j` of `M(ℝ)`, the
  restriction of `w : G(ℝ) →* ℂˣ` along the Levi embedding `D.j`.

It also declares, as a local instance, that the real points of an affine
group scheme of finite type over `ℝ` form a locally compact group
(`rationalPoint_locallyCompactSpace`), so that the Haar lines `Mes` and
their duals are defined for `G(ℝ)` and `M(ℝ)`.

## Setting

- `G`, `M` are affine group schemes of finite type over `ℝ`, with
  automorphisms `θ` of `G` and `τ` of `M` and a Levi chart `D : LeviChart θ τ`
  embedding `M` in `G` by `D.j`. The twisted space `M̃(ℝ)` is
  `rationalTwist τ`, with twisted conjugation `y⁻¹ p τ(y)`.
- `X : RealJData D R a` holds the data of `weightedJ` (module
  `Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral`): the
  parabolic heights, the larger Levi spaces, the measures and the
  centralizer representatives `X.C p`. Its neutral centralizer
  `X.neutral p = neutralPoints (X.C p).i` is the group of real points of the
  neutral component of the algebraic centralizer of `p`, as a subgroup of
  `M(ℝ)`.
- `w : rationalPoints G →* ℂˣ` is the character `ω`.
- The ambient tests are `ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)`,
  for a charted space structure on `G(ℝ)` modelled on `V`, as in
  `weightedJ`. The orbital side uses the smooth compactly supported tests
  `manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)` on `M(ℝ)`, for a
  smooth manifold structure on `M(ℝ)` modelled on the finite-dimensional
  space `W`.
- `hint` is the absolute convergence of every orbital integral
  `∫_{N(p)\M(ℝ)} ω_M(x) f(x⁻¹ p τ(x))` of a test on `M(ℝ)`, for every
  orbital datum `t : OrbitalDatum X.neutral` (a point, a Haar measure `dm` on
  `M(ℝ)` and an orbit measure on `N(p)\M(ℝ)` with a Haar measure `dh` on
  `N(p) = X.neutral p`).
- `O t` is the orbital form `orbitalForm` of the datum `t` (module
  `Langlands.Stabilization.Local.WeightedReal.OrbitalPairing`), and
  `orbitalSpan O` is the span of all these forms, `D_orb(M̃(ℝ), ω)`. It is
  a space of linear forms on the tests of `M(ℝ)`, not the space of
  geometric distributions `D_géom`.

## Statement

`RealOrbitalPairingStatement X w hint` assumes:

1. `ω` is continuous on `G(ℝ)`;
2. every twisted conjugacy class in `M(ℝ)` is locally closed;
3. for all `p, y ∈ M(ℝ)` some isomorphism of topological groups from
   `X.neutral p` onto `X.neutral (y⁻¹ p τ(y))` is conjugation `c ↦ y⁻¹ c y`;
4. `X.neutral p` has finite index in the full centralizer of `p`;
5. `ElementLaws V X w` (module
   `Langlands.Stabilization.Local.WeightedReal.ElementLaws`): `weightedJ`
   is linear in the test; it scales by `c(dg', dg) / c(dh', dh)` when the
   Haar measures `dg` of `G(ℝ)` and `dh` of `X.neutral p` change to `dg'`
   and `dh'`, where `c` is `haarScalarFactor`; it is multiplied by
   `ω(j(y))⁻¹` when `p` is replaced by `y⁻¹ p τ(y)` and `dh` by its
   transport under conjugation; it vanishes when `ω_M` is nontrivial on the
   full centralizer of `p`.

It concludes that there is exactly one linear map

`Φ : orbitalSpan O ⊗ HaarLine.Dual M(ℝ) → (C_c^∞(G(ℝ)) ⊗ HaarLine.Mes G(ℝ) → ℂ)`

such that, for every orbital datum `t` with point `p`, Haar measure `dm` on
`M(ℝ)` and Haar measure `dh` on `X.neutral p`, every Haar measure `dg` on
`G(ℝ)` and every test `f`,

`Φ (O_t ⊗ dm*) (f ⊗ dg) = weightedJ X w p dg dh f`.

Here `dm* = HaarLine.dualVec _ dm` is the dual vector of `dm` in the dual
of the Haar line `Mes(M(ℝ))`, and `dg = HaarLine.vec _ dg` is the vector of
`dg` in the Haar line `Mes(G(ℝ))`.

The orbital form `O_t` depends on `dm` and on the orbit measure, while
`weightedJ` depends only on `dg` and `dh`. The statement says that the
value at `O_t ⊗ dm*` and `f ⊗ dg` depends only on this tensor, and that
these values determine a linear map.

## Relation to the general pairing

`OrbitalPairingStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalPairing`) is the same
assertion for an arbitrary locally compact second countable group and an
arbitrary family `J p dh`, with hypotheses on the orbital forms (local
closedness of classes, equivariance of the centralizer subgroups, detection
by tests supported near the point when `ω` is trivial on the centralizer,
vanishing when it is not) and on `J` (scaling in `dh`, conjugation,
vanishing). Here `J p dh` is the linear form `f ⊗ dg ↦ weightedJ X w p dg dh f`
on `C_c^∞(G(ℝ)) ⊗ Mes(G(ℝ))`, which is well defined by linearity in `f` and
the scaling in `dg`. The detection hypothesis is the content of
`ManifoldOrbitalDetectionStatement` (module `OrbitalDetection`), which needs
the continuity of `ω`; the vanishing of orbital forms is the content of
`OrbitalCancellationStatement` (module `OrbitalCancellation`), which needs
the normality and finite index of `X.neutral p` in the full centralizer.
Normality follows from hypothesis 3 at `y` in the centralizer of `p`.

## Mathematical origin

MW V.1.3 (Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, printed p. 474) defines the weighted orbital integral
`J^{G̃}_{M̃}(γ, ω, f)` for `γ ∈ D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*` and
`f ∈ C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))`, from its values on elements `γ ∈ M̃(ℝ)`
(MW II.1.2, printed pp. 185–186). The definition on elements uses Haar
measures on `G(ℝ)` and on the neutral centralizer `M_γ(ℝ)`; the
transformation laws under change of these measures and of the
representative of the class make the value a function of the orbital
distribution tensored with the dual Haar line. The statement makes this
passage explicit for the real integral `weightedJ`.
