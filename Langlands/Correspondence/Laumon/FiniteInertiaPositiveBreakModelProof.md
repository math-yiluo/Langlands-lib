# Finite-image models of the positive breaks on inertia: proof

Module `Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof`. The theorem
`Langlands.Henniart.Laumon.finiteInertiaPositiveBreakModel` proves
`Langlands.Henniart.Laumon.FiniteInertiaPositiveBreakModelStatement` (module
`Langlands.Correspondence.Laumon.SlopeIntegrality`) at its universe parameters `u₁`, `u₂`, `u₄`.

## The statement

Let `K` be a nonarchimedean local field, `Ω` a separable closure, `I` the absolute inertia group
`Langlands.LocalGalois.SepClosed.absoluteInertia K Ω` (a subgroup of `Ω ≃ₐ[K] Ω` with the
subspace topology of the Krull topology), and `ℓ` a prime different from the residue
characteristic `p` (`((ℓ : ℕ) : 𝓀[K]) ≠ 0`). For every `A` in
`FiniteRepresentation.{0, u₂, u₄} (PadicAlgCl ℓ) I` that is `IsLadicContinuous` and
`IsLadicDefinedOverFiniteExtension`, there is `B` of the same kind that is continuous, is defined
over a finite extension of `ℚ_ℓ`, has finite image, has the rank of `A`, and has, for every
`u > 0`, a space of vectors fixed by `G^u ∩ I` of the same dimension as that of `A`.

## Route

The Markdown page of `Langlands.Correspondence.Laumon.SlopeIntegrality` describes a construction
through a stable lattice and the finiteness of the wild image. The proof here does not use the
finiteness of the wild image or a lattice. It uses only the continuity of `A` and three
properties of wild inertia `P` (module `Langlands.Galois.Local.WildInertiaCommutators`): all
commutators of `I` lie in `P`; every element of `P` has `p`-power powers converging to `1`;
`G^u ≤ P` for `u > 0`. The two ingredients are:

1. **Triviality near the identity on wild inertia.** Write `M(g)` for the matrix of `ρ(g)` in a
   basis, with the entrywise sup norm. If `x ∈ P` and `‖M(x) - 1‖ < 1`, then `ρ(x) = 1`. Over the
   ultrametric field `PadicAlgCl ℓ`, `p` has norm one (as `p ≠ ℓ`), so
   `‖M(x) ^ (p ^ a) - 1‖ = ‖M(x) - 1‖` for all `a`
   (`Langlands.UltrametricMatrix.eq_one_of_forall_exists_norm_pow_sub_one_lt`, module
   `Langlands.Analysis.UltrametricMatrixPower`); by continuity of `ρ` and the convergence
   `x ^ (p ^ a) → 1`, the left side becomes arbitrarily small, so `M(x) = 1`.
2. **Twisting by characters trivial on wild inertia.** The algebraic theorem
   `Langlands.CommutatorTwistModel.exists_model` (module
   `Langlands.Representation.CommutatorTwistModel`): for `Z` containing all commutators, `N`
   normal of finite index and `ρ` trivial on `N ⊓ Z`, over an algebraically closed field of
   characteristic zero, there is a representation `σ` on the same space, trivial on `N`, whose
   fixed spaces under every subgroup of `Z` have the dimensions of those of `ρ`. It is built from
   twists of the factors of a composition series by characters of `G` trivial on `Z`.

## The proof

After introducing the data, let `ρ = A.representation`, `b = Module.finBasis` of the carrier and
`M(g) = LinearMap.toMatrixAlgEquiv b (ρ g)`.

1. `isOpen_setOf_norm_sub_one_lt`: the set `{g | ‖M(g) - 1‖ < r}` is open for `r > 0`. By
   `Matrix.norm_lt_iff` it is a finite intersection of sets
   `{g | ‖b.repr (ρ g (b j)) i - δ i j‖ < r}`, open because the matrix entries are continuous
   (`continuous_entry`: the entry is a linear form on `Module.End`, continuous for the module
   topology by `IsModuleTopology.continuous_of_linearMap`).
2. `exists_open_normal_subset`: the neighbourhood `{g | ‖M(g) - 1‖ < 1}` of `1` in `I` contains
   an open normal subgroup `N` of finite index. Some neighbourhood of `1` in `Ω ≃ₐ[K] Ω` has
   trace on `I` inside it; it contains the fixing subgroup of a finite Galois subextension `L`
   (`InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois`). That fixing subgroup is open
   (`IntermediateField.fixingSubgroup_isOpen`), normal
   (`IsGalois.fixingSubgroup_normal_of_isGalois`) and of finite index (it is the kernel of
   restriction to the finite group `L ≃ₐ[K] L`, `IntermediateField.restrictNormalHom_ker`), and
   `N` is its preimage in `I`.
3. Let `Z` be the preimage of `localWildInertia K Ω` in `I`. It contains every commutator
   (`Langlands.Ramification.Local.commutator_mem_localWildInertia`).
4. `eq_one_of_mem_localWildInertia`: `ρ` is trivial on `N ⊓ Z`, by ingredient 1. The norm of
   the residue characteristic is one by `norm_ringChar_eq_one` (`ringChar 𝓀[K]` is a prime not
   dividing `ℓ`, so coprime to `ℓ`; `Padic.norm_natCast_eq_one_iff` and
   `PadicAlgCl.norm_extends`). For `ε > 0` the set `{g | ‖M(g) - 1‖ < ε}` is a neighbourhood
   of `1`, so it contains `x ^ (p ^ a)` for some `a`
   (`Langlands.Ramification.Local.exists_pow_mem_of_mem_localWildInertia`), and
   `M(x ^ (p ^ a)) = M(x) ^ (p ^ a)`.
5. `Langlands.CommutatorTwistModel.exists_model` with `Z`, `N` and `ρ` gives `σ` on the carrier
   of `A`, trivial on `N`; take `B = FiniteRepresentation.of σ`. The rank of `B` is that of `A`
   since the carrier is the same.
6. `B` has finite image (`finite_range_of_forall_mem_eq_one`): `σ` factors through the finite
   quotient `I ⧸ N` (by `Langlands.CommutatorTwistModel.finite_range_comp_subtype` with `Z = ⊤`).
7. `B` is continuous (`continuous_of_forall_mem_eq_one`): `σ` is constant on each coset `g N`,
   which is open, so `σ` is locally constant, hence continuous for every topology on the target.
8. `B` is defined over a finite extension of `ℚ_ℓ`
   (`isLadicDefinedOverFiniteExtension_of_finite_range`): in the basis `Module.finBasis`, its
   matrix entries form a finite set, as the image is finite; the extension of `ℚ_ℓ` they
   generate is finite-dimensional (`IntermediateField.finiteDimensional_adjoin`), each entry
   being algebraic over `ℚ_ℓ` in `PadicAlgCl ℓ`.
9. For `u > 0`, `G^u ≤ P`
   (`Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia`), so
   the preimage of `G^u` in `I` lies in `Z`, and the fixed-space dimensions of `σ` and `ρ` under
   it agree by step 5. The hypothesis that `A` is defined over a finite extension is not used.

## Declarations of the module

All are in the namespace `Langlands.Henniart.Laumon.FiniteInertiaPositiveBreakModel`, except
the final theorem `Langlands.Henniart.Laumon.finiteInertiaPositiveBreakModel`.

- `continuous_of_forall_mem_eq_one (f : G →* M) (N) (hN : IsOpen N) (hf : ∀ n ∈ N, f n = 1)`:
  for a topological group `G` and any topology on the monoid `M`, `f` is continuous.
- `finite_range_of_forall_mem_eq_one (f : G →* M) (N) [N.Normal] [N.FiniteIndex] hf`:
  `Set.range f` is finite.
- `isLadicDefinedOverFiniteExtension_of_finite_range ℓ σ (hfin : (Set.range σ).Finite)`:
  `IsLadicDefinedOverFiniteExtension ℓ (FiniteRepresentation.of σ)` for a representation `σ`
  of any group on a finite-dimensional space over `PadicAlgCl ℓ`.
- `continuous_entry ℓ ρ hρ b i j`: for `ρ` continuous for the module topology on `Module.End`,
  each matrix entry `g ↦ b.repr (ρ g (b j)) i` is continuous.
- `isOpen_setOf_norm_sub_one_lt ℓ ρ hρ b (hr : 0 < r)`: step 1.
- `norm_ringChar_eq_one K ℓ hℓ : ‖((ringChar 𝓀[K] : ℕ) : PadicAlgCl ℓ)‖ = 1`.
- `eq_one_of_mem_localWildInertia K Ω ℓ ρ hρ hℓ b hx hx1`: step 4.
- `exists_open_normal_subset K Ω (hU : U ∈ 𝓝 1)`: step 2.

Every declaration of the module depends at most on `propext`, `Classical.choice` and
`Quot.sound`.
