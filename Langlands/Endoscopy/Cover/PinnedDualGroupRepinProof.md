# Repinning a pinned complex dual group along a splitting of its torus: proof

Module `Langlands.Endoscopy.Cover.PinnedDualGroupRepinProof`.

This module proves `PinnedDualGroup.RepinStatement` (module
`Langlands.Endoscopy.Cover.PinnedDualGroupRepin`) as `PinnedDualGroup.repin`. Let
`D : PinnedDualGroup P b L` be a pinned complex dual group realized in the matrix L-group `L`, let
`e : P.flip ≃ P'.flip` be an equivalence of root pairings, `j = D.torusEmbedding ∘ e^*`, and for each
simple root `i` of a base `b'` of `P'` let `x i : ℂ → GL_n(ℂ)` be an injective homomorphism into
`L.dual` with `j(t) x_i(c) j(t)⁻¹ = x_i(t(α_i^∨) c)` (`IsDualRootHom`). Then `P'` is reduced and
some `D' : PinnedDualGroup P' b' L` has torus embedding `j` and simple root embeddings `x i`.

## Mathematical source

The underlying facts are standard for a connected reductive group `Ĝ` over `ℂ` with maximal torus
`T̂` (Springer, *Linear Algebraic Groups*, 2nd ed., 7.4.3 and 8.1.1; Borel, *Linear Algebraic
Groups*, 2nd ed., 13.18): for a root `α`, the root space `𝔤_α` is a line, and a nontrivial
homomorphism `u : 𝔾_a → Ĝ` with `t u(c) t⁻¹ = u(α(t) c)` is an isomorphism onto the root subgroup
`U_α`, determined by its differential, which spans `𝔤_α`. A pinning is a choice of base and of a
nonzero vector of each simple root space, so a family of such homomorphisms for the simple roots
of a base determines a pinning whose root maps are the given homomorphisms. In the statement the
homomorphisms `x i` are only abstract group homomorphisms `ℂ → GL_n(ℂ)`; the Lean proof shows
that they are polynomial and recovers them from their velocities.

## The new pinned dual group

`D'` is `PinnedDualGroup.repinned` applied to the following data.

- Group, matrix representation, closed embedding, maximal torus, and the equality
  `L.dual = ρ(Ĝ(ℂ))` are those of `D`.
- The root datum equivalence is `e ∘ D.datum : R(Ĝ, T̂) ≃ P'.flip`
  (`RootPairing.Equiv.comp`).
- The base `PinnedDualGroup.repinBase` is `b'.flip` carried back along the inverse of
  `e ∘ D.datum` (`RootPairing.Base.map`). `PinnedDualGroup.mem_repinBase_iff` shows that its
  support corresponds to the support of `b'`.
- The torus point is `D.torusPoint ∘ e^*`, where `PinnedDualGroup.dualComp e` is
  `t ↦ t ∘ e` on `Hom(Y', ℂ^×)`. The character values of `D` at `e^* t` give the required
  character values. Hence `D'.torusEmbedding t = D.torusEmbedding (t ∘ e) = j t` holds by
  definition.
- The root-line trivializations are `PinnedDualGroup.linePinning`. For each simple root `a` of the
  new base, `PinnedDualGroup.rootLine a` is a trivialization `ℂ ≃ 𝔤_a` given by
  `splitRootLieLine` (the root spaces of a split maximal torus are lines). `Repin.lineEquiv`
  rescales it so that it sends `1` to a chosen nonzero vector `ℓ_a ∈ 𝔤_a`
  (`Repin.lineEquiv_one_val`, `PinnedDualGroup.linePinning_rootVector`).

`P'` is reduced because the root datum of the pinning is reduced. Reducedness over `ℤ` is
invariant under equivalences (`Repin.isReduced_of_equiv`), which gives it for `P'.flip`, and passes
from `P'.flip` back to `P'` (`Repin.isReduced_of_flip`, through Mathlib's
`RootPairing.instFlipIsReduced`, since the weight spaces of a root pairing over `ℤ` are torsion
free, `Repin.isTorsionFree_weight`).

## The vectors `ℓ_a`

Let `a` be a simple root of the new base and `i' = (e ∘ D.datum)(a) ∈ b'.support`.

1. `Repin.isDualRootHom_of_comp` turns the relation of `x i'` with `j` and `α_{i'}^∨` into the
   relation with `D.torusEmbedding` and `y = e⁻¹(α_{i'}^∨)`. The root `a` of `Ĝ` is matched with
   `y` by `D.datum`: `D.datum(a) = y` (from `RootPairing.Hom.root_weightMap_apply`). `y ≠ 0`
   because coroots are nonzero, and `x i' ≠ 1` because `x i'` is injective.
2. `PinnedDualGroup.exists_lieVector_of_isDualRootHom` applies to `u = x i'`. In a basis of
   weight vectors of `T̂` (the weight spaces of the representation `ρ` give an internal direct
   sum), the conjugation relation makes every matrix entry of `r ↦ u(r)` a Laurent polynomial in
   `r` (`RootsForward.laurent_entries_of_eigenbasis`, module
   `Langlands.Endoscopy.Cover.PinnedDualGroupRootsForward`). An additive curve with such entries is polynomial
   (`RootsForward.polyCurve_of_laurent`), so `u` is a `PolyCurve` with velocity `V = u'(0)`. Injectivity makes
   `V ≠ 0` (`PolyCurve.velocity_ne_zero`, `RootsForward.injective_of_conj`). Differentiating the conjugation
   relation (`RootsForward.velocity_conj`) shows that `V` raises the weights of `ρ` by the character `χ`
   matched with `y`. `V` is the differential of a Lie vector `ℓ` of `Ĝ`
   (`PinnedDualGroup.exists_kernelDifferential_eq_velocity`). Since `ρ` is a closed embedding, `ℓ` lies in the
   weight space `𝔤_χ`
   (`SplitPinning.mem_weightSpace_of_kernelDifferential_mem_representationWeightShift`), and
   `ℓ ≠ 0`.
3. Injectivity of `D.datum` on characters gives `χ = a`. `PinnedDualGroup.exists_lieVector_repin`
   collects steps 1–3: `ℓ_a ∈ 𝔤_a`, `ℓ_a ≠ 0`, and `dρ(ℓ_a)` is the velocity of `r ↦ x_{i'}(r)`.

## The root embeddings

`PinnedDualGroup.rootEmbedding_eq_of_velocity` shows the following for any pinned dual group and a
simple root `i`. Suppose a homomorphism `u` has a polynomial matrix curve whose velocity is `dρ` of
the pinned root vector. Then the simple root embedding at `i` is `u`. The simple root embedding is
`r ↦ ρ(N(r))` for the normalized root map `N : 𝔾_a → Ĝ` of the pinning
(`SplitPinning.normalizedSimpleRootParametrizations`). For any homomorphism `f : 𝔾_a → Ĝ`, the
curve `r ↦ ρ(f(r))` is polynomial: its entries are the entries of `ρ` at the `ℂ[X]`-point
`Repin.polyPoint f`, and `Repin.polynomialSubgroup_curvePoint` holds. Its velocity is `dρ(df(ε))`
(`Repin.velocity_curve`), where `ε` is the standard tangent vector of `𝔾_a`; this is computed by
specializing `X ↦ ε` in the dual numbers (`Repin.epsPoint_eq`). For `f = N` the normalization
`df(ε) = X_a` (field `derivative`) makes the two velocities equal. A polynomial one-parameter
subgroup `w` of `GL_m(ℂ)` satisfies the matrix differential equation `w' = V w`
(`Repin.derivative_mat`), so its Taylor coefficients at `0` are determined by `w(0) = 1` and `V`.
Hence two such subgroups with the same velocity are equal (`Repin.eq_of_velocity_eq`).

In `PinnedDualGroup.repin` the pinned root vector of `D'` at `a` is `ℓ_a`, and its differential is
the velocity of `x_{i'}`. So `D'.rootEmbedding i = x i` for every `i ∈ b'.support`.
