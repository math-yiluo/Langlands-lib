# Compact-average test functionals and their constant terms

The module `Langlands.Representation.Jacquet.StandardAverageTestFunctional` computes the
constant term along a standard parabolic subgroup of the coefficients of one kind of smooth
linear form: a smooth linear form of a representation of the Levi factor, composed with a
covariant map and with the average over a small compact open subgroup. It then passes to the
weak part of that constant term, and derives a criterion for the existence of a smooth linear
form whose weak constant term matches a prescribed function. Every theorem of the module is
proved. The definition `AverageTestDualIdentity` is a predicate that collects the hypotheses
of that criterion; the module asserts it nowhere, it only uses it as a hypothesis.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, DOI 10.1017/S1474748003000082,
registered as `waldspurger-2003-plancherel`. The proof of formula (4) in Proposition V.1.1
(printed p. 292) computes `⟨π(a)v, v̌⟩` for `a ∈ A_{M'}` with `|α(a)|_F` small for every
`α ∈ Σ(P')`: then `v` is right invariant under `a^{-1}(Ū' ∩ K)a`, and
`⟨π(a)v, v̌⟩ = γ(G|M')^{-1} δ_{P'}(a)^{1/2} ⟨π'(a)v(1), (J_{P̄'|P'}(π̌')v̌)(1)⟩`. On a
sufficiently deep cone, Casselman's asymptotic identity equates the normalized matrix
coefficient with its Jacquet coefficient, so there the Jacquet coefficient agrees with the
explicit Levi coefficient obtained from the integral. Both of these Levi coefficient functions
are `A_{M'}`-finite, so uniqueness on cones identifies the constant term with the explicit Levi
coefficient (Théorème I.4.1 and Proposition I.6.2, printed pp. 245 and 249–250). Unitarity of
the central character identifies this coefficient with its weak part. The first lines of
printed p. 291 compare two Jacquet coefficient functions in the same way in the proof of
formula (3).

This module carries out the same contraction argument for a different linear form. The source
pairs `π(a)v` with a dual vector `v̌` supported in `P'(Ū' ∩ K)`. Here the linear form is
`ℓ(x) = w(E(e_{K₁} x))`, where `E` is any map with the covariance of the evaluation
`v ↦ v(1)` of the source. The derivation is internal; the conclusion is the analogue of the
source's identity without the factor `γ(G|M')^{-1}` and without an intertwining operator,
because no integral over `Ū'` occurs.

## Setting

`F` is a nonarchimedean local field, `G` a group scheme over `F` with the standard data of
`StandardCasselmanConstantTerm`: a maximal split torus `i : S → G`, a generic cocharacter `ν`,
a set `J` of simple roots with standard cocharacter `ζ` (`hζ`), the standard parabolic
`P_J = M_J U_J` with Levi points `standardLeviPoints i ν J`, radical points
`standardUnipotentPoints i ν J` and opposite radical points
`standardOppositeUnipotentPoints i ν J`, a compatible split component `q : A → S` (`hA`), and
a compact-open normal basis `B` of the topology of `G(F)` at `1` (`hB`) whose members have the
Iwahori factorization and contraction properties of `StandardParabolicBasisMember` (`hmem`).

`ρ` is a smooth representation of `G(F)` on `V`, `σ` a smooth representation of `M_J(F)`,
`E : V → σ` a linear map, `w` a smooth linear form on `σ` and `K₁ ∈ B`.
`δ^{1/2}` denotes `standardHalfModulus i ν J`, the square root of the modulus of `U_J(F)`.

## Contents

- `Compact.orbitMean_apply`: for a representation `τ` of a group `H` with finite orbits, the
  orbit mean of `τ(h)v` equals that of `v`.
- `averageTestLinear hB ρ hρ σ E w hK₁`: the linear form `x ↦ w(E(e_{K₁} x))`, where `e_{K₁}`
  is `Compact.averageMap` for the compact open subgroup `K₁` (the orbit mean, the normalized
  average over `K₁`). `averageTestLinear_apply` unfolds it.
- `averageTestLinear_translate`: it is invariant under `ρ(k)` for `k ∈ K₁`.
- `averageTestFunctional`: the same linear form as an element of `SmoothDual ρ`, fixed by `K₁`;
  `averageTestFunctional_apply` evaluates it.
- `averageTestLinear_lattice` (**lattice computation**). Assume
  - `hE`: `E(ρ(m u) x) = δ^{1/2}(m) σ(m) E(x)` for `m ∈ M_J(F)`, `u ∈ U_J(F)` and `x ∈ V`;
  - `hsmall`: `σ̌(m) w = w` for `m ∈ M_J(F) ∩ K₁`;
  - `hdelta`: `δ^{1/2}(m) = 1` for `m ∈ M_J(F) ∩ K₁`.

  Then for every `v ∈ V` and `m₀ ∈ M_J(F)` there is `ε > 0` such that, for every `x` in the
  chamber `CAepsilon F A (standardParabolicComponentCharacters i ν J q) ε` with image `a` in
  `M_J(F)` (`standardComponentHom hA x`),

  `ℓ(ρ(m₀ a) v) = δ^{1/2}(m₀ a) · w(σ(m₀ a) E(v))`.

- `coefficientConstantTerm_averageTestFunctional` (**constant term**). Assume moreover that
  `ρ` and `σ` are admissible, and let `b` be a stable pairing of the standard Casselman data
  `D = standardCasselmanPairingData hG hi hν hζ hB hA hmem`. Then the constant term of the
  coefficient of `ℓ = averageTestFunctional … w hK₁` and `v`, normalized by
  `standardRadicalModulus i ν J`, is

  `D.coefficientConstantTerm ρ b (standardRadicalModulus i ν J) ℓ v = fun m => w(σ(m) E(v))`.

- `exists_mem_basis_averageTest_hypotheses`: for every smooth linear form `w` on `σ` there is
  `K₁ ∈ B` satisfying `hsmall` and `hdelta`.
- `standardLevi_compactOpen_cofinal`: every open subgroup of `M_J(F)` contains a compact open
  subgroup, namely `K ∩ M_J(F)` for a suitable `K ∈ B`.
- `jacquetComp_covariant`: if `α` is an intertwining map from the normalized Jacquet module of
  `ρ` along `U_J` (`normalizedActionOfModulus ρ (standardUnipotentPoints i ν J) …
  (standardRadicalModulus i ν J)`) to `σ`, then `E = α ∘ Jacquet.mk` satisfies the covariance
  `hE`.

The remaining results use the weak part `weakPart (standardComponentHom hA)` of a function on
`M_J(F)`: its component on the generalized eigenspaces of right translation by the split
component `A(F)` whose exponents are unitary. Their setting adds an instance
`WeaklyLocallyCompactSpace D.M` and the hypotheses `hj` (the image of `A(F)` is central in
`M_J(F)`), `hr` and `hl` (the two normalized Jacquet actions of `D` are admissible), which enter
`StablePairingData.unitaryCoefficientTensorConstantTerm`: the coefficient of the unitary weight
projections of the normalized Jacquet classes of `v` and of `ℓ`, paired by `b`. Here
`D = standardCasselmanPairingData hG hi hν hζ hB hA hmem`, and `b` is a stable pairing of `D`.

- `weakPart_coefficient_of_unitary_scalar`: if `A(F)` acts on `σ` through a character `ψ` with
  `|ψ(a)| = 1` (hypothesis `hscalar`: `σ(standardComponentHom hA a) y = ψ(a) y`), then every
  coefficient `m ↦ w(σ(m) y)` of `σ` is its own weak part.
- `unitaryCoefficientTensorConstantTerm_averageTestFunctional` (**weak constant term**). Under
  the hypotheses of `coefficientConstantTerm_averageTestFunctional` and `hscalar` with `ψ`
  unitary,

  `unitaryCoefficientTensorConstantTerm … b (v ⊗ ℓ) = fun m => w(σ(m) E(v))`

  for `ℓ = averageTestFunctional … w hK₁` and every `v ∈ V`.
- `exists_averageTestFunctional_of_dualIdentity` (**test functionals from a dual identity**).
  Let `ρ` and `σ` be admissible, `ψ` unitary with `hscalar`, `E` with `hE`, `X` a type with a
  map `φ : X → M_J(F)` and a point `x₀` with `φ(x₀) = 1` (`hx₀`), and
  `L : V → SmoothDual ρ → X → ℂ` a function with
  - `hLE`: `L(v, ℓ, x) = 0` whenever `E(v) = 0`;
  - `S` a set of smooth linear forms on `σ` that separates the vectors of `σ` up to
    translation (`hS`: for every `y ≠ 0` there are `w ∈ S` and `m ∈ M_J(F)` with
    `w(σ(m) y) ≠ 0`);
  - `hdual`: for every `w ∈ S` there is `K₁ ∈ B` satisfying `hsmall` and `hdelta` with
    `L(v, ℓ_w, x) = w(σ(φ x) E(v))` for all `v` and `x`, where
    `ℓ_w = averageTestFunctional … w hK₁`;
  - `hne`: `L(v, ℓ, x) ≠ 0` for some `v`, `ℓ`, `x`.

  Then some smooth linear form `ℓ` on `V` satisfies
  `unitaryCoefficientTensorConstantTerm … b (v ⊗ ℓ) (φ x) = L(v, ℓ, x)` for all `v` and `x`,
  and `L(v, ℓ, x) ≠ 0` for some `v` and `x`. The map `φ` lets `L` be indexed by another
  parametrization of the Levi points, such as the rational points of a Levi subgroup scheme.
- `AverageTestDualIdentity hB hA ρ hρ φ L` (**dual-identity data**), for `φ : X → M_J(F)` and
  `L : V → SmoothDual ρ → X → ℂ`: there are a smooth representation `σ` of `M_J(F)` on a space
  in the universe of `V` and a linear map `E : V → σ` such that `σ` is admissible, `A(F)` acts
  on `σ` through a character `ψ` with `|ψ(a)| = 1` (`hscalar`), `E` satisfies `hE`, `L`
  satisfies `hLE`, and some set `S` of smooth linear forms on `σ` satisfies `hS` and `hdual`
  (all as in the previous item).
- `exists_averageTestFunctional_of_averageTestDualIdentity`: if `ρ` is admissible,
  `AverageTestDualIdentity hB hA ρ hρ φ L` holds, `φ(x₀) = 1` and `hne` holds, then the
  conclusion of `exists_averageTestFunctional_of_dualIdentity` holds for every stable pairing
  `b` of `D`.

## Proofs

**`averageTestLinear_lattice`.** Let `U₀` be an open subgroup fixing `ρ(m₀)v` and `K₂ ∈ B`
with `K₂ ⊆ U₀`. The intersection `Γ` of `K₂` with the opposite radical points is compact,
because the opposite radical points form a closed subgroup
(`isClosed_rationalPoint_subgroup` for `Standard.unipotentHom i (-ν) (Neg.neg '' J)`). The
contraction property of `K₁` (the last field of `StandardParabolicBasisMember`) gives `ε > 0`
such that `a^{-1}(K₁ ∩ Ū_J)a ⊆ Γ` for every `a` in `standardComponentCAepsilon i ν J q ε`.
Hence every `l ∈ K₁ ∩ Ū_J(F)` fixes `ρ(m₀ a)v`, since `a` is central in `M_J(F)`
(`standardComponentHom_commute`).

The linear form `w ∘ E` takes the same value at every point of the `K₁`-orbit of
`ρ(m₀ a)v`, so it takes this value at the orbit mean (`map_orbitMean_of_forall_eq`). To see
this, write `k^{-1} = l m₁ n` with `l ∈ Ū_J`, `m₁ ∈ M_J`, `n ∈ U_J`, all in `K₁` (the Iwahori
factorization of `K₁`). Then `k = m₁^{-1} (m₁ n^{-1} m₁^{-1}) l^{-1}`, where the middle factor
lies in `U_J(F)` because `M_J(F)` normalizes `U_J(F)`. The element `l^{-1}` fixes `ρ(m₀ a)v`,
and `hE` (with `m = m₁^{-1}` and `u` the middle factor) gives
`E(ρ(k)ρ(m₀ a)v) = δ^{1/2}(m₁^{-1}) σ(m₁^{-1}) E(ρ(m₀ a)v)`. Here `δ^{1/2}(m₁^{-1}) = 1` by
`hdelta`, and `w ∘ σ(m₁^{-1}) = w` by `hsmall`. A last application of `hE` with `u = 1` gives
`E(ρ(m₀ a)v) = δ^{1/2}(m₀ a) σ(m₀ a)E(v)`.

**`coefficientConstantTerm_averageTestFunctional`.** Let `y` be the strictly contracting
element of `A(F)` supplied by `hA.strictElement_spec`, and `Z ⊆ M_J(F)` the cyclic subgroup
generated by its image `g`; it is central in `M_J(F)` and generated by `g`. Both functions are
in the coefficient space of an admissible representation: the constant term by
`exists_admissible_coefficientConstantTerm` of the stable pairing, and `m ↦ w(σ(m)E(v))` by
`matrixCoefficient_mem_coefficientFunctionSpace`. By
`eq_of_mem_coefficientFunctionSpace_of_eqOn_cones` it suffices to show, for every `m`, that
the two functions agree at `m g^r` for all large `r`. The asymptotics of the stable pairing
(`standard_lattice_asymptotics` applied to `ρ(m)v`) give `ε₁ > 0` with
`ℓ(ρ(m a)v) = δ^{1/2}(m a) · CT(m a)` on the chamber of size `ε₁`
(`StablePairingData.inv_sqrt_mul_eq_coefficientConstantTerm`), and the lattice computation
gives `ε₂ > 0` with `ℓ(ρ(m a)v) = δ^{1/2}(m a) · w(σ(m a)E(v))` on the chamber of size `ε₂`.
Since `y^r` lies in the chamber of size `min ε₁ ε₂` for large `r`
(`eventually_pow_mem_standardCone`), dividing by `δ^{1/2}(m g^r) ≠ 0` gives the equality.

**`exists_mem_basis_averageTest_hypotheses`.** The smooth contragredient is smooth
(`isSmooth_smoothContragredient`), so an open subgroup `H` of `M_J(F)` fixes `w`. The kernel of
`standardRadicalModulus i ν J` is open (`isOpen_ker_standardRadicalModulus`). Their
intersection is open in the subspace topology of `M_J(F)`, so it is `U ∩ M_J(F)` for an open
set `U` of `G(F)` containing `1` (`isOpen_induced_iff`). A member `K₁ ∈ B` with `K₁ ⊆ U`
(the basis property of `B`) has both properties; `δ^{1/2}(m) = 1` because
`standardRadicalModulus i ν J m = 1`.

**`standardLevi_compactOpen_cofinal`.** An open subgroup `H` of `M_J(F)` is `U ∩ M_J(F)` for an
open set `U` of `G(F)` containing `1`; a member `K ∈ B` with `K ⊆ U` gives
`K ∩ M_J(F) ⊆ H`, which is open, and compact because `M_J(F)` is closed
(`isClosed_standardLeviPoints`) and `K` is compact.

**`jacquetComp_covariant`.** For `u ∈ U_J(F)` the Jacquet class of `ρ(u)x` is that of `x`
(`Jacquet.mk_apply_subgroup`). For `m ∈ M_J(F)` the normalized action satisfies
`mk(ρ(m)y) = δ^{1/2}(m) · R(m) mk(y)` (`normalizedActionOfModulus_mk`, with
`δ^{1/2}(m) ≠ 0`), and `α` intertwines `R` with `σ`.

**`weakPart_coefficient_of_unitary_scalar`.** By `hscalar`, `y` lies in the simultaneous
generalized eigenspace of `σ ∘ standardComponentHom hA` with exponent `ψ` (order `1`). The
Library lemma `weakPart_coefficient` computes the weak part of a coefficient of a finite sum of
such vectors as the coefficient of the sum over the unitary exponents; with the single exponent
`ψ`, which is unitary, nothing is removed.

**`unitaryCoefficientTensorConstantTerm_averageTestFunctional`.** The coefficient tensor
constant term of `D` is right finite under `A(F)` on every tensor: on a pure tensor it lies in
the coefficient space of an admissible representation
(`exists_admissible_coefficientConstantTerm`, then `isRightFinite_of_mem_coefficientFunctionSpace`
with the centrality `standardComponentHom_range_central`), and right finiteness is preserved
under sums. So `StablePairingData.weakPart_coefficientTensorConstantTerm_eq_unitary` identifies
the unitary coefficient with the weak part of the constant term. The constant term of
`v ⊗ ℓ` is `m ↦ w(σ(m)E(v))` by `coefficientConstantTerm_averageTestFunctional`, which is its
own weak part by `weakPart_coefficient_of_unitary_scalar`.

**`exists_averageTestFunctional_of_dualIdentity`.** Take `v₀`, `ℓ₀`, `x₁` with
`L(v₀, ℓ₀, x₁) ≠ 0`; then `E(v₀) ≠ 0` by `hLE`. By `hS` there are `w ∈ S` and `m ∈ M_J(F)`
with `w(σ(m)E(v₀)) ≠ 0`. Let `K₁` be given by `hdual` for `w` and
`ℓ = averageTestFunctional … w hK₁`. Then `L(v, ℓ, x) = w(σ(φ x)E(v))`, which is the unitary
coefficient of `v ⊗ ℓ` at `φ x` by `unitaryCoefficientTensorConstantTerm_averageTestFunctional`.
For the nonvanishing take `v = ρ(m)v₀` and `x = x₀`: the covariance `hE` with `u = 1` gives
`E(ρ(m)v₀) = δ^{1/2}(m) σ(m)E(v₀)`, so `L(ρ(m)v₀, ℓ, x₀) = δ^{1/2}(m) w(σ(m)E(v₀))`, which is
nonzero because `δ^{1/2}(m) ≠ 0` (`standardHalfModulus_ne_zero`).

**`exists_averageTestFunctional_of_averageTestDualIdentity`.** Unpack the predicate into `σ`,
`E`, `ψ` and the hypotheses, and apply `exists_averageTestFunctional_of_dualIdentity`.
