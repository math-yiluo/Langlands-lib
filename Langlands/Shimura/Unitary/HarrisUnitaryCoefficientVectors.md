# The vectors of `V ⊗ M` fixed by the factors away from the distinguished place

Module `Langlands.Shimura.Unitary.HarrisUnitaryCoefficientVectors`, namespace
`Langlands.Shimura`. It builds on `HarrisUnitaryCoefficientCohomology` and uses
`tensorRightCoefficientIntertwiners` from `RelativeCohomologyTensorCoefficients`.

Let `σ = harrisArchimedeanInvolution n I d`. Its unitary group `σ.unitary` is the real unitary
group of Harris's signature, and `HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` is the
complexification of its Lie algebra. The pair `harrisUnitaryPair n I d` has this Lie algebra
and the compact group `K₀,∞ = harrisUnitaryK n I d`. The pair `harrisUnitaryPair n Unit ()`
belongs to the factor at the distinguished index `d` alone, with compact group
`K₁ = harrisUnitaryK n Unit ()`. The factors away from `d` form the compact group
`K' = harrisFactorComplement n d`.

For a module `(ρ, π)` of `harrisUnitaryPair n I d` on `V` and a coefficient system `(ξK, ξ)` on a
finite-dimensional `W` with irreducible differential `ξ`, the module
`HarrisUnitaryCoefficientCohomology` proves
\[
H^q\Big(\prod_{i\in I}\mathfrak{gl}_n(\mathbb C), K_{0,\infty}; V \otimes W\Big) \;\cong\;
H^q\big(\mathfrak{gl}_n(\mathbb C), K_1; (V \otimes M)_0 \otimes S\big),
\]
where `M` is an irreducible representation of `K'` inside `W`, `S = Hom_{K'}(M, W)`, and
`(V ⊗ M)₀` is the subspace of `V ⊗ M` fixed by the elements of `K₀,∞` with component `1` at `d`
and killed by the elements of `∏ 𝔤𝔩_n(ℂ)` with component `0` at `d`. This module computes
`(V ⊗ M)₀` when `(ρ, π)` is a `(𝔤, K)`-module (`IsGKModule`): under
`v ⊗ m ↦ (φ ↦ φ(m) v)` it is the space `Hom_{K'}(M^*, V)` of linear maps from the dual of `M`
to `V` that intertwine the action of `K'`. Hence
\[
H^q\Big(\prod_{i\in I}\mathfrak{gl}_n(\mathbb C), K_{0,\infty}; V \otimes W\Big) \;\cong\;
H^q\big(\mathfrak{gl}_n(\mathbb C), K_1; \operatorname{Hom}_{K'}(M^*, V) \otimes S\big),
\]
where the factor at `d` acts on `Hom_{K'}(M^*, V)` by composition with its action on `V`.

Matrix sizes. The definitions and theorems of this module hold for every `n : ℕ`, as do those
of the modules it builds on. For `n ≥ 1` the real group is `U(n - 1, 1) × ∏_{i ≠ d} U(n)`, the
factor at `d` is `U(n - 1, 1)` and `K₁ = harrisUnitaryK n Unit () = U(n - 1) × U(1)`. The
factor at `d` is noncompact for `n ≥ 2`. For `n = 1` it is `U(0, 1) ≅ U(1)`, which is compact.
At `n = 0` the matrix rings on `Fin 0` have one element, so all the groups are trivial and the
Lie algebras are zero (the convention of `HarrisUnitaryArchimedeanPair.md`). The names
`U(n - 1, 1)` and `U(n - 1) × U(1)` refer to `n ≥ 1`. The factors away from `d` are the groups
`U(n)` for every `n`. Their product `K'` is compact, and it is trivial when `n = 0` or
`I = {d}`.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`. Proposition 4.11(ii),
  printed p. 129, uses cohomology with coefficients at all the real places. Lemme 3.9 and
  Corollaire 3.11, printed p. 118, treat one real place, a group `U(p, q)` and a coefficient
  system of it.

The statements are elementary and are not taken from Clozel's paper. They make the reduction
of `HarrisUnitaryCoefficientCohomology` explicit: the coefficients at the factor at `d` become
the multiplicity space `Hom_{K'}(M^*, V)` of the dual of `M` in `V`, tensored with the
coefficient system `S` of the factor at `d`. The proofs are self-contained, given the Library's
relative cohomology and the modules named above.

## Tensor products with a finite-dimensional space

For complex vector spaces `V` and `M` with `M` finite-dimensional:

- `tensorDualHomEquiv V M : V ⊗ M ≃ Hom(M^*, V)` sends `v ⊗ m` to `φ ↦ φ(m) v`
  (`tensorDualHomEquiv_tmul`). It is the composite of the swap `V ⊗ M ≅ M ⊗ V`, the
  isomorphism `M ≅ M^{**}` (`Module.evalEquiv`) and Mathlib's `dualTensorHomEquiv`.
- `tensorDualHomEquiv_map`: `A ⊗ B` corresponds to `T ↦ A ∘ T ∘ Bᵀ`, where `Bᵀ = B.dualMap`.
- `tensorDualHomEquiv_lie`: `A ⊗ 1 + 1 ⊗ B` corresponds to `T ↦ A ∘ T + T ∘ Bᵀ`.
- `hasDerivAt_tmul` (product rule): let `a : ℝ → V` and `b : ℝ → M` be curves such that
  `s ↦ ℓ(a(s))` has derivative `ℓ(a')` at `0` for every linear functional `ℓ` on `V`, and
  `s ↦ ℓ(b(s))` has derivative `ℓ(b')` at `0` for every `ℓ` on `M`. Then for every linear
  functional `Λ` on `V ⊗ M`, `s ↦ Λ(a(s) ⊗ b(s))` has derivative
  `Λ(a' ⊗ b(0) + a(0) ⊗ b')` at `0`. The proof expands `b(s)` in a basis `e_j` of `M`:
  `Λ(x ⊗ y) = Σ_j e_j^*(y) Λ(x ⊗ e_j)`, and each summand is a product of two differentiable
  scalar functions.

## The compact factors and the actions on `M`

- `harrisFactorComplement_le_harrisUnitaryK`: `K'` lies in `K₀,∞`.
- `harrisFactorKProjection_eq_one_iff`: an element of `K₀,∞` has component `1` at `d`
  (`harrisFactorKProjection n d k = 1`) exactly when it lies in `K'`.
- `harrisFactorKInclusion_commute`: the image of `K₁` commutes with these elements.

Let `M` be a subrepresentation of the restriction of `ξK` to `K'`
(`harrisFactorComplementRep ξK`), with the actions `ρ_M = harrisFactorPartK M` and
`π_M = harrisFactorPartLie M hξ` of the module `HarrisUnitaryCoefficientFactor`.

- `harrisFactorPartK_apply_coe_of_mem`: on `K'`, `ρ_M` is `ξK`.
- `harrisFactorPartK_inclusion`, `harrisFactorPartLie_inclusion`: the factor at `d` and its Lie
  algebra act on `M` by `1` and by `0`.
- `harrisFactorPartLie_apply_coe_of_projection_eq_zero`: on the elements with component `0` at
  `d`, `π_M` is `ξ`.

## Invariants of `K'` are killed by its Lie algebra

Let `(ρ, π)` be a `(𝔤, K₀,∞)`-module, `hGK : (harrisUnitaryPair n I d).IsGKModule ρ π`, and let
`ξ` be the differential of `ξK` (`hξ : IsHarrisUnitaryDifferential ξK ξ`).

- `harrisFactorComplementCurve hY hYd` is the one-parameter subgroup `s ↦ exp(sY)` of an
  element `Y` of the real form with component `0` at `d`, as a curve in `K₀,∞`. It takes
  values in `K'` (`harrisFactorComplementCurve_projection`), starts at `1`, and is tangent to
  `Y` for the pair `harrisUnitaryPair n I d`.
- `harrisCoefficientPart_hasDerivAt`: along this curve, every matrix coefficient
  `s ↦ Λ((ρ ⊗ ρ_M)(exp(sY)) t)` of `V ⊗ M` has derivative `Λ((π ⊗ 1 + 1 ⊗ π_M)(Y) t)` at `0`.
  On pure tensors this is `hasDerivAt_tmul`, with the derivative condition of `hGK` for `V`
  and `hξ` for `M` (`M` is finite-dimensional because `W` is); it extends to all tensors by
  additivity.
- `harrisCoefficientPartLie_eq_zero`: if `t ∈ V ⊗ M` is fixed by every element of `K₀,∞` with
  component `1` at `d`, then `t` is killed by every `Y` with component `0` at `d`. For `Y` in
  the real form, every matrix coefficient along `exp(sY)` is constant, so its derivative
  `Λ((π ⊗ 1 + 1 ⊗ π_M)(Y) t)` is `0` for every `Λ`. A general `Y` with component `0` at `d` is
  `Y₁ + i Y₂` with `Y₁`, `Y₂` of this kind (`harrisFactorComplementLie_induction`).

So for a `(𝔤, K₀,∞)`-module the condition on the Lie algebra in the definition of `(V ⊗ M)₀`
follows from the condition on the group.

## The intertwiners from `M^*`

- `harrisCoefficientPartRep M` is the representation `k ↦ ρ_M(k)` of `K₀,∞` on `M`, and its
  dual `(harrisCoefficientPartRep M).dual` acts on `M^*` by `φ ↦ φ ∘ ρ_M(k⁻¹)`.
- `harrisCoefficientHom ρ M` is the subspace of linear maps `T : M^* → V` with
  `T ∘ ρ_M^*(k) = ρ(k) ∘ T` for every `k ∈ K₀,∞` with component `1` at `d`, that is, the space
  `Hom_{K'}(M^*, V)` of `K'`-intertwiners from the dual of `M` to `V`.
- `harrisCoefficientHomPostcomp ρ M A hA` is the endomorphism `T ↦ A ∘ T` of this space, for an
  endomorphism `A` of `V` commuting with `ρ(k)` for these `k`
  (`harrisCoefficientHomPostcomp_lie`: it turns commutators into commutators).
- `harrisCoefficientHomK ρ M` is the representation `h ↦ (T ↦ ρ(incl h) ∘ T)` of `K₁`, and
  `harrisCoefficientHomLie M hρ` is the Lie algebra map `X ↦ (T ↦ π(incl X) ∘ T)` of
  `𝔤𝔩_n(ℂ)`, where `incl` is the inclusion of the factor at `d` and `hρ` is the compatibility
  `ρ(k) π(X) = π(Ad(k) X) ρ(k)`. Both preserve the space because the factor at `d` commutes with
  `K'` (`harrisFactorKInclusion_rho_commute`, `harrisFactorLieInclusion_pi_commute`).

## The identification `(V ⊗ M)₀ ≅ Hom_{K'}(M^*, V)`

Let `harrisCoefficientPartK ρ M` and `harrisCoefficientPartLie π M hξ` be the actions
`ρ ⊗ ρ_M` and `π ⊗ 1 + 1 ⊗ π_M` on `V ⊗ M` (module `HarrisUnitaryCoefficientCohomology`).

- `tensorDualHomEquiv_harrisCoefficientPartK`, `tensorDualHomEquiv_harrisCoefficientPartLie`:
  under `tensorDualHomEquiv`, `(ρ ⊗ ρ_M)(k)` becomes `T ↦ ρ(k) ∘ T ∘ ρ_M(k)ᵀ` and
  `(π ⊗ 1 + 1 ⊗ π_M)(X)` becomes `T ↦ π(X) ∘ T + T ∘ π_M(X)ᵀ`.
- `tensorDualHomEquiv_mem_harrisCoefficientHom` and
  `harrisCoefficientPartK_eq_of_mem_harrisCoefficientHom`: `t` is fixed by the elements of
  `K₀,∞` with component `1` at `d` exactly when the corresponding map lies in
  `harrisCoefficientHom ρ M`. Since `ρ_M(k)ᵀ = ρ_M^*(k⁻¹)`, the equation
  `ρ(k) ∘ T ∘ ρ_M(k)ᵀ = T` for all such `k` is the intertwining equation for all such `k⁻¹`.
- `mem_harrisFactorVectors_iff_mem_harrisCoefficientHom`: for a `(𝔤, K₀,∞)`-module `V`,
  `t ∈ (V ⊗ M)₀` exactly when its map lies in `harrisCoefficientHom ρ M`. The condition on the
  Lie algebra is supplied by `harrisCoefficientPartLie_eq_zero`.
- `harrisCoefficientVectorsEquiv hξ M hGK` is the resulting linear isomorphism
  `(V ⊗ M)₀ ≃ Hom_{K'}(M^*, V)`, the restriction of `tensorDualHomEquiv`
  (`harrisCoefficientVectorsEquiv_apply_coe`).
- `harrisCoefficientVectorsEquiv_unitK`, `harrisCoefficientVectorsEquiv_unitLie`: it carries
  the actions `harrisFactorVectorsUnitK` and `harrisFactorVectorsUnitLie` of the one-factor pair
  on `(V ⊗ M)₀` to `harrisCoefficientHomK` and `harrisCoefficientHomLie`. The factor at `d` acts
  trivially on `M` (`harrisCoefficientPartRep_inclusion`, `harrisFactorPartLie_inclusion`), so
  only its action on `V` remains. `harrisCoefficientVectorsIntertwiner` is the isomorphism as a
  coefficient intertwiner of the one-factor pair.

## The cohomology equivalence

Assume `hGK`, that `W` is finite-dimensional, `hξ`, `hirr : IsIrreducibleLieRepresentation ξ`
and `hM : IsAtom M` (an irreducible representation of `K'`). Then
`harrisCoefficientHomCohomologyEquiv hGK hξ hirr M hM q` is a linear isomorphism between

- `(harrisUnitaryPair n Unit ()).tensorCohomology (harrisCoefficientHomK ρ M)
  (harrisCoefficientHomLie M hGK.2.2.2) ((harrisFactorMultiplicityK M).comp
  (harrisUnitaryK n Unit ()).subtype) (harrisFactorMultiplicityLie M hξ) q`, the relative
  cohomology of the one-factor pair with coefficients in `Hom_{K'}(M^*, V) ⊗ S`, and
- `harrisUnitaryTensorCohomology ρ π ξK ξ q`, the relative cohomology of the product pair with
  coefficients in `V ⊗ W`,

for every `n : ℕ` and every degree `q`. It is the inverse of the isomorphism induced on
cohomology by the bijective coefficient intertwiner
`harrisCoefficientVectorsIntertwiner ⊗ 1_S` (`tensorRightCoefficientIntertwiners`,
`cohomologyEquivOfBijective`), followed by `harrisCoefficientCohomologyEquiv`.
`nontrivial_harrisUnitaryTensorCohomology_iff_hom` states that
`harrisUnitaryTensorCohomology ρ π ξK ξ q` is nontrivial exactly when this cohomology of the
one-factor pair is.

No finiteness, admissibility or irreducibility is assumed of `V`.

## Scope

The module does not identify `Hom_{K'}(M^*, V)` with a representation of the factor at `d`
given in another way, for instance as a tensor factor of an irreducible representation of the
product group. It computes no cohomology of the one-factor pair, and it proves no
Euler–Poincaré or vanishing statement.
