# Additivity of the torsion Swan conductor

This module proves that the Swan conductor with finite field coefficients,
`torsionCompletionSwan` of [`EulerPoincare`](EulerPoincare.md), is additive on short exact
sequences of étale sheaves, when the characteristic of the coefficient field differs from the
residue characteristic. This is Raynaud 1965, §1, Proposition 1 (a) (printed p. 131, PDF p. 4),
used in the proof of the finite-coefficient Grothendieck–Ogg–Shafarevich formula (§4, printed
p. 136) to pass to Grothendieck groups of coefficient modules.

Recall the definition. For an étale sheaf `F` of modules over a finite field `Λ` on a nonempty
open `U` of an integral scheme `C`, a place `Q` of the function field `K(C)` above an open `W`,
and a completion datum `D` at `Q` (an isomorphism `D.φ` from the absolute Galois group of
`κ((t))` to the decomposition group `Gal(K(C)^sep / K_Q)`), let `M = torsionBoundaryModule Λ F Q`
be the local Galois module of `F` at `Q`. Then
`torsionCompletionSwan Λ F D = ∫_{v > 0} log_{|Λ|} (|M| / |M^{G^v}|) dv`, where `G^v` is the
upper ramification group of `κ((t))` (`localAbsoluteUpperRamificationGroup`) acting on `M`
through `D.φ`.

## Route

Raynaud (§1, p. 130) defines the Swan conductor of a finite `ℓ`-torsion Galois module `M` through
Swan's projective `ℤ_ℓ[G]`-module `P_G` of character `a_G − u_G`, as `cl_R Hom_G(P_G, M)`, and
deduces (a) from the projectivity of `P_G` (p. 131); [`EulerPoincare`](EulerPoincare.md) explains
why that invariant agrees with `torsionCompletionSwan`. The proof here does not use `P_G`: it
works with the integral definition above. For `v > 0` the group `G^v` lies in the wild inertia group, so on a
finite discrete module it acts through a finite `p`-group, `p` the residue characteristic. For a
module killed by a prime `ℓ ≠ p`, averaging over that `p`-group lifts invariants through a
surjection, so taking `G^v`-invariants is exact and the integrands add up at each `v > 0`.

## Statements

Algebra.

- `natCard_eq_mul_of_exact`: for additive maps `f : A → B`, `g : B → C` of abelian groups with
  `f` injective, `g` surjective and `ker g = im f` (stated elementwise), `|B| = |A| · |C|`
  (`Nat.card`).
- `permOfMul`: a family `ρ : Γ → (V →+ V)` with `ρ 1 = id` and `ρ (a b) = ρ a ∘ ρ b`, as a group
  homomorphism `Γ →* Equiv.Perm V`.
- `natCard_invariants_eq_mul`: let a group `Γ` act additively on abelian groups `V₁, V₂, V₃` by
  families `ρ₁, ρ₂, ρ₃` (only `ρ₂` is assumed multiplicative), with an equivariant short exact
  sequence `0 → V₁ → V₂ → V₃ → 0`, `V₂` finite and `V₃` killed by a prime `ℓ`. Let `H ≤ Γ` be a
  subgroup such that for every `γ ∈ H` some power `γ^(p^n)` acts trivially on `V₂`, where `p ≠ ℓ`
  is prime. Then `|V₂^H| = |V₁^H| · |V₃^H|`.

Galois groups and ramification groups of `κ((t))`, `κ` a finite field.

- `exists_fixingSubgroup_forall_ρ_eq`: if `Gal(Ω/K)` (`Ω/K` Galois) acts on a finite discrete
  module `M` of a topological group `G` through a continuous homomorphism `φ`, then some finite
  Galois subextension `L` has `Gal(Ω/L)` acting trivially on `M`.
- `exists_pow_mem_fixingSubgroup_of_mem_localWildInertia`: for `σ` in the wild inertia group of
  `κ((t))` and a finite Galois extension `L` of `κ((t))`, some power `σ^(p^n)`, `p` the
  characteristic of `κ`, fixes `L`.
- `exists_pos_forall_mem_fixingSubgroup`: for a finite Galois extension `L` of `κ((t))`, some
  upper ramification group `G^u` with `u > 0` fixes `L`.
- `swanIntegrand M φ b v`: the real number `log_b (|M| / |M^{G^v}|)` for an action `M` of `G` on
  an abelian group and `φ : Gal(κ((t))^sep / κ((t))) →* G`.
- `natCard_invariants_pos`, `natCard_invariants_le`, `natCard_invariants_mono`: for finite `M`,
  `0 < |M^{G^v}| ≤ |M|`, and `|M^{G^v}|` increases with `v`.
- `swanIntegrand_antitone`: for finite `M` and `b > 1`, `v ↦ swanIntegrand M φ b v` is
  antitone.
- `exists_swanIntegrand_eq_zero`: for a finite discrete module `M` and continuous `φ`, the
  integrand vanishes for all `v` beyond some `u₀`.
- `integrableOn_swanIntegrand`: under the same hypotheses and `b > 1`, the integrand is
  integrable on `(0, ∞)`.
- `isDiscreteModule_of_injective`, `isDiscreteModule_of_surjective`: an action with an injective
  equivariant map to a discrete module is discrete; the image of a discrete module under a
  surjective equivariant map is discrete (the second for `G` with separately continuous
  multiplication).
- `swanIntegrand_add`: for continuous `φ`, an equivariant short exact sequence
  `0 → M₁ → M₂ → M₃ → 0` of actions with `M₂` finite and discrete and `M₃` killed by a prime
  `ℓ` different from the characteristic of `κ`, and `v > 0`, the integrand of `M₂` at `v` is the
  sum of those of `M₁` and `M₃`.
- `integral_swanIntegrand_add`: under the same hypotheses, `G` with separately continuous
  multiplication and `b > 1`, the integral of the integrand over `(0, ∞)` is additive.

Sheaves. Here `Λ` is a field, `C` an integral scheme, `U, W` nonempty opens of `C` and `Q` an
ideal of the integral closure of `Γ(C, W)` in `K(C)^sep`.

- `henselianGeometricPoint U Q`: the geometric point `Spec K(C)^sep → Spec K_Q → U`, where
  `Spec K_Q → U` is `henselianPoint` of [`BoundaryMonodromy`](BoundaryMonodromy.md).
- `torsionBoundaryFiber Λ U Q`: the functor from étale sheaves of `Λ`-modules on `U` to abelian
  groups giving the underlying group of `torsionBoundaryModule`; `torsionBoundaryFunctor Λ U Q`:
  the functor to `Gal(K(C)^sep / K_Q)`-actions, with `torsionBoundaryFunctor_obj`
  (`(torsionBoundaryFunctor Λ U Q).obj F = torsionBoundaryModule Λ F Q`, by definition) and
  `torsionBoundaryFunctor_map_hom`.
- `torsionBoundaryFiberIso`: `torsionBoundaryFiber Λ U Q` is naturally isomorphic to the stalk
  functor at `henselianGeometricPoint U Q` followed by the forgetful functor to abelian groups;
  `torsionBoundaryFiberAddEquiv` is its component at a sheaf, as an additive equivalence.
- Instances: `torsionBoundaryFiber Λ U Q` preserves finite limits, finite colimits and zero
  morphisms. `shortExact_map_torsionBoundaryFiber`: it carries short exact sequences of sheaves
  to short exact sequences.
- `finite_torsionBoundaryFiber`: for `Λ` finite and `F` a finite sheaf (`IsFiniteSheaf`: finitely
  generated stalks), the local Galois module of `F` is finite.
- `ringChar_nsmul_torsionBoundaryFiber`: the local Galois module is killed by the characteristic
  of `Λ`.
- `isDiscreteModule_torsionBoundaryModule`: the local Galois module is a discrete module.

Swan conductors.

- `torsionCompletionSwan_eq_integral`: `torsionCompletionSwan Λ F D` is the integral over
  `(0, ∞)` of `swanIntegrand (torsionBoundaryModule Λ F Q) D.φ |Λ|` (by definition).
- `torsionCompletionSwan_add`: for `Λ` a finite field, a short exact sequence
  `0 → F₁ → F₂ → F₃ → 0` of étale sheaves of `Λ`-modules on `U` (a `ShortComplex` that is
  `ShortExact`) with `F₂` finite, and a completion datum `D` at `Q` with
  `ringChar Λ ≠ ringChar D.κ`,
  `torsionCompletionSwan Λ F₂ D = torsionCompletionSwan Λ F₁ D + torsionCompletionSwan Λ F₃ D`.
- `ringChar_eq_of_ringHom`: a ring homomorphism from a division ring to a nontrivial ring
  preserves the characteristic.
- `ringChar_placeCompletionDatum_κ`: for `X` an integral scheme over a field `k` and a completion
  datum `D` at a place of `K(X)`, `ringChar D.κ = ringChar k`.
- `torsionCompletionSwan_add_of_ringChar_ne`: for `X` an integral scheme over a field `k`, a
  nonempty open `U ⊆ X`, a finite field `Λ` with `ringChar Λ ≠ ringChar k`, a short exact
  sequence `0 → F₁ → F₂ → F₃ → 0` of étale sheaves of `Λ`-modules on `U` with `F₂` finite, and
  every completion datum `D` at every place `Q`,
  `torsionCompletionSwan Λ F₂ D = torsionCompletionSwan Λ F₁ D + torsionCompletionSwan Λ F₃ D`.

## Proofs

- `natCard_eq_mul_of_exact`: Lagrange's theorem for `ker g ≤ B`, with `B / ker g ≅ C` and
  `ker g = im f ≅ A`.
- `natCard_invariants_eq_mul`. The image `T` of `H` in `Equiv.Perm V₂` under `permOfMul ρ₂` is a
  finite `p`-group by hypothesis, so `|T| = p^k`; choose `a` with `a · p^k ≡ 1 (mod ℓ)`. Given
  `z ∈ V₃^H`, write `z = g y` and put `s = Σ_{τ ∈ T} τ y`. Then `a • s` is `H`-invariant
  (left translation permutes `T`) and `g (a • s) = (a · p^k) • z = z` since `ℓ` kills `V₃`. So
  `V₂^H → V₃^H` is surjective; it is exact in the middle since `f` is equivariant and injective,
  and `natCard_eq_mul_of_exact` applies to `0 → V₁^H → V₂^H → V₃^H → 0`.
- `exists_fixingSubgroup_forall_ρ_eq`: the set of `σ` with `φ σ` in the stabilizer of every
  `m ∈ M` is a finite intersection of preimages of open stabilizers, hence a neighbourhood of `1`
  in the Krull topology, and so contains some `Gal(Ω/L)`
  (`InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois`).
- `exists_pow_mem_fixingSubgroup_of_mem_localWildInertia`: the wild inertia group is the
  intersection over finite Galois `L` of the preimages of the lower ramification groups
  `G_1(L/κ((t)))` (`absoluteUpperWildInertia`), and `G_1(L/κ((t)))` is a `p`-group
  (`isPGroup_lowerRamificationGroup_one_level` of
  [`EndWildInertiaPGroup`](EndWildInertiaPGroup.md)); the kernel of restriction to `L` is
  `Gal(Ω/L)`.
- `exists_pos_forall_mem_fixingSubgroup`: `exists_pos_forall_absoluteFiniteRestriction_eq_one`
  (in `Langlands.LocalFactor.Ramification.Herbrand.LocalWildRestriction`) and the same kernel
  identification.
- `swanIntegrand_antitone`: the upper ramification groups decrease
  (`localAbsoluteUpperRamificationGroup_antitone`), so `|M^{G^v}|` increases, and `log_b` is
  monotone for `b > 1`.
- `exists_swanIntegrand_eq_zero`: some `Gal(Ω/L)` acts trivially on `M`, and some `G^{u₀}`
  lies in `Gal(Ω/L)`; for `v ≥ u₀`, `M^{G^v} = M` and the integrand is `log_b 1 = 0`.
- `integrableOn_swanIntegrand`: an antitone function is integrable on the compact interval
  `[0, u₀]`, and the integrand is `0` on `(u₀, ∞)`.
- `isDiscreteModule_of_injective`, `isDiscreteModule_of_surjective`: the stabilizer of `x` equals,
  respectively contains, an open stabilizer in the other module (`Subgroup.isOpen_mono`).
- `swanIntegrand_add`. Some `Gal(Ω/L)` acts trivially on `M₂`. For `v > 0`, `G^v` lies in the
  wild inertia group (`localAbsoluteUpperRamificationGroup_le_localWildInertia`), so each of its
  elements has a power `σ^(p^n)` in `Gal(Ω/L)`, acting trivially on `M₂`. Then
  `natCard_invariants_eq_mul` with `H = G^v` gives `|M₂^{G^v}| = |M₁^{G^v}| · |M₃^{G^v}|`, and
  `natCard_eq_mul_of_exact` gives `|M₂| = |M₁| · |M₃|`; `log_b` of a product of positive numbers
  is the sum of the `log_b`.
- `integral_swanIntegrand_add`: `M₁` and `M₃` are finite and discrete, so the three integrands
  are integrable, and they satisfy the pointwise identity on `(0, ∞)`.
- `torsionBoundaryFiberIso`: `torsionBoundaryFiber` is the pullback along `henselianPoint`,
  then the fibre at the Galois point `Spec K(C)^sep → Spec K_Q`; the fibre commutes with the
  forgetful functor (`sheafFiberCompIso`), and the fibre of a pullback is the fibre at the
  composite point (weil-conjectures, `Etale.upperStarCompUliftSheafFiberIso`, with
  `uliftSheafFiberIso`).
- The exactness instances transfer along `torsionBoundaryFiberIso` from the stalk functor and
  `forget₂`; `shortExact_map_torsionBoundaryFiber` is `ShortComplex.ShortExact.map_of_exact`.
- `finite_torsionBoundaryFiber`: the stalk of a finite sheaf is a finitely generated, hence
  finite, `Λ`-module (`Scheme.IsFiniteSheaf.isFinitelyGenerated_sheafFiber`, Mathlib's
  `Module.finite_of_finite`), and `torsionBoundaryFiberAddEquiv` transports finiteness.
- `ringChar_nsmul_torsionBoundaryFiber`: through `torsionBoundaryFiberAddEquiv`, multiplication by
  `ringChar Λ` on the stalk is the scalar action of `(ringChar Λ : Λ) = 0`.
- `isDiscreteModule_torsionBoundaryModule`: weil-conjectures, `Scheme.isDiscreteModule_galoisPoint`.
- `torsionCompletionSwan_add`: `torsionBoundaryFunctor` carries the short exact sequence to an
  equivariant sequence of abelian groups that is short exact by
  `shortExact_map_torsionBoundaryFiber`; the middle term is finite and discrete, the third is
  killed by the prime `ringChar Λ`, `D.φ` is continuous and `|Λ| > 1`, so
  `integral_swanIntegrand_add` applies.
- `ringChar_placeCompletionDatum_κ`: the characteristic is preserved along the ring
  homomorphisms `k → Γ(X, ⊤) → K(X) → K_Q → κ((t))` (the third is the algebra map to the
  decomposition field, the last the embedding `D.ι₀`) and `κ → κ((t))`.
- `torsionCompletionSwan_add_of_ringChar_ne`: `torsionCompletionSwan_add` with
  `ringChar_placeCompletionDatum_κ`.

`#print axioms torsionCompletionSwan_add` lists only `propext`, `Classical.choice` and
`Quot.sound`.
