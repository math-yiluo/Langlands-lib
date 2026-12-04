# Uniform polynomial annihilators on the images of compact intertwiners

Module `Langlands.Representation.Archimedean.GKCompactAnnihilator` turns an operator `T`
that preserves every subspace of a finite power `ι → V` stable under the componentwise action
of a family of operators `ρ k` into finite-dimensionality of the spaces of intertwiners
`gkIntertwiners ρ m τ` from matrix representations `τ`, provided `T` is the restriction of an
ambient operator whose monic polynomials have finite-dimensional kernels. Commuting with the
`ρ k` alone does not suffice for this; the hypothesis on finite powers is what the proofs use. The spaces
`gkIntertwiners ρ m τ` are those of the Library's admissibility condition
`IsAdmissibleGKModule` (module `GKModule`). The module generalizes the algebraic part of
`Langlands.Automorphic.CuspidalAdmissible.CompactCasimirAnnihilator` from the standard compact
group and its compact Casimir operator to an arbitrary index set `K` and an arbitrary
operator `T`. It reuses that module's `IsPiStable T W` (the subspace `W ⊆ ι → V` is stable
under the componentwise operator `piEnd ι T`) and the polynomial lemmas `aeval_intertwine`,
`aeval_mem_of_stable` and `aeval_charpoly_restrict_apply` of
`Langlands.Automorphic.CuspidalAdmissible.PolynomialRayleigh`.

## Closure properties

In namespace `Langlands.Automorphic.CuspidalAdmissible.IsPiStable`: `IsPiStable.one` (the
identity preserves every subspace), `IsPiStable.smul` (scalar multiples) and `IsPiStable.sub`
(differences). They add to the existing `IsPiStable.zero`, `.add`, `.mul` and `.sum`.

## The uniform annihilator

`Langlands.Archimedean.exists_monic_annihilator_of_piStable`. Let `V` be a complex vector
space, `ρ : K → Module.End ℂ V` any family of operators indexed by a type `K`, and `T` an
operator on `V` such that for every finite type `ι` (in the universe of `V`) every subspace
`W ⊆ ι → V` with `IsPiStable (ρ k) W` for all `k` also satisfies `IsPiStable T W`. Let
`σ : K → (Fin m → ℂ) → (Fin m → ℂ)` be any family of maps. Then there is a monic polynomial
`p` such that `p(T) (φ v) = 0` for every linear map `φ : (Fin m → ℂ) → V` with
`φ (σ k v) = ρ k (φ v)` for all `k` and `v`, and every `v`.

The proof is the one of `exists_annihilator_of_piStable` in `CompactCasimirAnnihilator`:

1. Among the common kernels `⋂_{φ ∈ s} ker φ` of finite sets `s` of intertwining maps take a
   minimal one, `N₀ = ⋂_{φ ∈ s₀} ker φ`. By minimality, `N₀ ⊆ ker φ` for every intertwining
   `φ`.
2. The range `R₀` of `v ↦ (ψ v)_{ψ ∈ s₀}` is componentwise `ρ`-stable, hence `T`-stable, and
   finite-dimensional. Let `p` be the characteristic polynomial of `T` on `R₀`; it is monic.
3. For an intertwining `φ`, the range `R₁` of `v ↦ (φ v, (ψ v)_{ψ ∈ s₀})` (index type
   `Option s₀`) is also `T`-stable, so `p(T)` of this vector is `(φ v', (ψ v')_ψ)` for some
   `v'`. Forgetting the first coordinate intertwines the componentwise operators, so
   `(ψ v')_ψ = p(T|_{R₀}) (ψ v)_ψ = 0` by Cayley–Hamilton, that is `v' ∈ N₀ ⊆ ker φ`. Reading
   the first coordinate gives `p(T) (φ v) = φ v' = 0`.

## Finite intertwiner spaces

`Langlands.Archimedean.finiteDimensional_gkIntertwiners_of_piStable`. Let `K` be a group,
`V` a subspace of a complex vector space `S`, `ρ` a representation of `K` on `V`, `T` an
operator on `V` and `D` an operator on `S` with `T v = D v` for `v ∈ V` (as elements of `S`).
Assume that `T` preserves every componentwise `ρ`-stable subspace of `ι → V` as above, and that
the kernel of `p(D)` on `S` is finite-dimensional for every monic polynomial `p`. Then for
every `m` and every monoid homomorphism `τ : K →* Matrix (Fin m) (Fin m) ℂ`, the space
`gkIntertwiners ρ m τ` is finite-dimensional.

Proof: take the monic `p` of the uniform annihilator for `σ k x = τ k *ᵥ x`. Every
intertwiner `φ` maps into the kernel of `p(T)`, so its composite with the inclusion of `V`
maps into the kernel of `p(D)`. The resulting map from `gkIntertwiners ρ m τ` to the
finite-dimensional space of linear maps `(Fin m → ℂ) → ker p(D)` is linear and injective.

## Stability under the compact Lie algebra

Let `P : HarishChandraPair K L` be pair data (module `HarishChandraPair`), `ρ` a
representation of `K` on `V` and `π : L →ₗ⁅ℂ⁆ Module.End ℂ V` a Lie action such that for every
tangent curve `γ` of `X` (`P.IsTangent γ X`), every `v` and every linear functional `ℓ`,
`t ↦ ℓ (ρ (γ t) v)` has derivative `ℓ (π X v)` at `0`.

- `isPiStable_of_isTangent`: if `W ⊆ ι → V` (finite `ι`) is componentwise `ρ`-stable and `X`
  is the tangent vector of a curve, then `W` is componentwise `π X`-stable. A vector lies in
  `W` when every linear functional `μ` vanishing on `W` vanishes on it
  (`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff`). Writing
  `μ = ∑_i μ ∘ single i`, the function `t ↦ μ ((ρ (γ t) w_i)_i)` is identically `0` for
  `w ∈ W`, and its derivative at `0` is `μ ((π X w_i)_i)`; uniqueness of derivatives gives
  `0`. This is the argument of `isPiStable_compact` in `CompactCasimirAnnihilator`.
- `isPiStable_of_mem_kAlgebra`: for compatible pair data (`P.IsCompatible`), the same holds
  for every `X ∈ P.kAlgebra`, since compatibility puts `P.kAlgebra` in the complex span of the
  tangent vectors (`kAlgebra_le_span_tangent`) and componentwise stability is preserved by
  `0`, sums and scalar multiples.

## Provenance

The module is derived: it is the algebraic route of the Library module
`CompactCasimirAnnihilator`, stated for general data. The implication proved is the
following. Componentwise stability makes the ranges `R₀` and `R₁` of the two tuples of
intertwiners in the proof `T`-stable. The minimal common kernel and the Cayley–Hamilton
theorem on `R₀` then give one monic annihilator for all intertwiners from a fixed source `τ`,
and the finite-dimensional kernel of that polynomial in the ambient operator `D` gives
finite-dimensionality of the intertwiner space. The stability hypothesis cannot be weakened to
commuting with the `ρ k`: for the trivial group acting on the space with basis `(e_j)_{j ≥ 0}`
and `T e_j = j e_j`, every monic `p(T)` has finite-dimensional kernel, `T` commutes with the
action, and yet the intertwiners from the trivial one-dimensional representation form a space
isomorphic to the whole space. Here `T` does not preserve the stable line through
`e_0 + e_1`. The Lean route avoids `K`-types and uses only differentiation against linear
functionals and the Cayley–Hamilton theorem.
