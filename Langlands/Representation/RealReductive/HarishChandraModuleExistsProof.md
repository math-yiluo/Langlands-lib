# Every Fréchet representation of a linear real reductive group has a Harish-Chandra module

`Langlands.RealReductive.harishChandraModuleExists` proves
`Langlands.RealReductive.HarishChandraModuleExistsStatement`
(module `Langlands.Representation.RealReductive.HarishChandraModuleExists`) for all universe
levels: for every linear real reductive group `R : RealReductiveGroup 𝔸 G` and every Fréchet
representation `π` of `G`, the actions `harishChandraKAction R π` of `K = R.maximalCompact`
and `harishChandraLieAction R π` of `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤` on
`harishChandraSpace R π = V_K ∩ V^∞` satisfy `IsHarishChandraModuleOf R π`
(`isHarishChandraModuleOf_harishChandra`). There is no hypothesis on `R` or `π`.

Write `dπ(X) = lieDerivativeFrechet R π X` and `V^∞ = smoothVectorsFrechet R π`. The
analytic facts on `V^∞` are proved in
[SmoothVectorsLie](SmoothVectorsLie.md): `V^∞` is `G`-stable and `dπ(X)`-stable, `dπ(X)` is
complex linear on it, `π(g) dπ(X) v = dπ(Ad(g) X) π(g) v`, `X ↦ dπ(X) v` is real linear, the
bracket relation holds, and derivatives along curves through `1` are computed by the chain
rule.

## Stability of `V_K ∩ V^∞`

`HarishChandraSpace.action_mem`: for `k ∈ K`, `π(k)` preserves the `K`-finite vectors (they
form a subrepresentation, `FiniteVectors.IsFiniteVector.action`) and `V^∞`
(`action_mem_smoothVectorsFrechet`).

`HarishChandraSpace.lieDerivative_mem`: let `v ∈ V_K ∩ V^∞`. The span `S` of the orbit
`π(K) v` is finite-dimensional and lies in `V^∞`. Let `(bⱼ)` be the basis
`Module.finBasis ℝ 𝔤`; each `w ↦ dπ(bⱼ) w` is complex linear on `S`, and the sum `T` of
their ranges is finite-dimensional. For `w ∈ S` and any `Y`,
`dπ(Y) w = ∑ⱼ Yⱼ dπ(bⱼ) w ∈ T`, where `Yⱼ` are the coordinates of `Y`, by real linearity
in `Y` (`lieDerivativeLinear`). For `k ∈ K`,
`π(k) dπ(X) v = dπ(Ad(k) X) π(k) v ∈ T` because `π(k) v ∈ S`. So the span of the orbit of
`dπ(X) v` lies in `T` and `dπ(X) v` is `K`-finite; it is smooth by
`lieDerivativeFrechet_mem`. Connectedness of `K` is not used.

## The actions

- `harishChandraKAction R π k` is the restriction of `π(k)` to `V_K ∩ V^∞`
  (`coe_harishChandraKAction`).
- `harishChandraLieOperator R π X` is the restriction of `dπ(X)`, a complex-linear
  endomorphism. `harishChandraRealDerivative R π : 𝔤 →ₗ[ℝ] End_ℂ(V_K ∩ V^∞)` is
  `X ↦ harishChandraLieOperator R π X`; it is real linear by `lieDerivativeFrechet_add_left`
  and `lieDerivativeFrechet_smul_left`, and it respects brackets
  (`harishChandraRealDerivative_lie`, from `lieDerivativeFrechet_lie`).
- `harishChandraComplexDerivative R π` is its complex-linear extension
  `z ⊗ X ↦ z • dπ(X)` (`TensorProduct.AlgebraTensorModule.lift`), and
  `harishChandraLieAction R π` is this map as a homomorphism of complex Lie algebras. The
  bracket condition is checked on pure tensors by `⁅z ⊗ X, w ⊗ Y⁆ = zw ⊗ ⁅X, Y⁆`
  (`LieAlgebra.ExtendScalars.bracket_tmul`) and extended by additivity
  (`TensorProduct.inductionOn`).

The first two clauses of `IsHarishChandraModuleOf` hold by construction:
`ρ(k) x = π(k) x`, and `dπ(1 ⊗ X) x = 1 • dπ(X) x = lieDerivativeFrechet R π X x`.

## The `(𝔤_ℂ, K)`-module conditions

`isGKModule_harishChandra` checks the four conditions of
`R.harishChandraPair.IsGKModule`.

- *Finiteness.* The inclusion of `V_K ∩ V^∞` into `V` intertwines `ρ` with `π` restricted to
  `K` and is injective, so `FiniteVectors.isFiniteVector_map_iff` transfers the `K`-finiteness
  of `x` in `V` to `ρ`.
- *Continuity.* Fix `x` and a linear form `ℓ` on `V_K ∩ V^∞`. The orbit span `P` of `x` under
  `ρ` is finite-dimensional, and `exists_strongDual_eq_on_harishChandraSpace` gives a
  continuous linear form `f` on `V` equal to `ℓ` on `P`: a linear form on a finite-dimensional
  subspace extends to a continuous one (`SeparatingDual.dualMap_surjective_iff`, with
  `FrechetRepresentation.instSeparatingDual`). Then `ℓ(ρ(k) x) = f(π(k) x)`, which is
  continuous in `k` because the orbit map of a smooth vector is continuous.
- *Derivatives along tangent curves.* Let `R.IsPairTangent γ (1 ⊗ Y)`: `γ(0) = 1` and
  `t ↦ γ(t)` has derivative `Y` at `0` in `𝔸`. Extend `ℓ` from the finite-dimensional
  subspace spanned by the orbit of `x` and by `dπ(Y) x` to a continuous linear form `f`. Then
  `ℓ(ρ(γ t) x) = f(π(γ t) x)` and `ℓ(dπ(1 ⊗ Y) x) = f(dπ(Y) x)`, and
  `hasDerivAt_action_of_hasDerivAt_toUnits` gives the derivative.
- *Covariance.* `ρ(k) dπ(x) = dπ(Ad(k) x) ρ(k)` for `x = z ⊗ Y` follows from
  `action_lieDerivativeFrechet`, since `R.pairAdjoint k (z ⊗ Y) = z ⊗ Ad(k) Y`
  (`RealReductiveGroup.pairAdjoint_tmul`) and `R.maximalCompactAdjoint k Y` is `R.adjoint k Y`
  (both are conjugation by `R.toUnits k` in `𝔸`); additivity gives all `x`.

The proof uses neither compactness nor maximality of `R.maximalCompact`, nor connectedness,
admissibility, irreducibility or unitarity.

## Sources and comparison

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., AMS, 2000, 0.2.3–0.2.6, printed pp. 3–4
  (`borel-wallach-2000-continuous-cohomology-2nd-ed`): `V^∞` carries the derived action,
  `V_K ∩ V^∞` is stable under `𝔤`, and it is a `(𝔤, K)`-module. Borel–Wallach give no
  argument for these assertions.
- A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton, 1986
  (`knapp-1986-representation-theory-semisimple-groups`), Propositions 3.9 and 3.11, printed
  pp. 53–54, for Hilbert spaces, and Proposition 8.5, printed p. 208. In the second paragraph
  of the proof of Proposition 8.5, Knapp shows that the `K`-finite vectors are stable under
  `π(𝔤)` through `𝔨`-stability and exponentiation, which uses that `K` is connected; the proof
  here uses the identity with `Ad(k)` instead.

The statement page [HarishChandraModuleExists](HarishChandraModuleExists.md) describes the
statement and its sources.
