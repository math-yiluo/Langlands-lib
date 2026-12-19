# Reflection data for the fixed subtorus of a maximal split torus

Let `s : S → G` be a maximal split torus of a connected reductive group `G` over a field `k`,
let `σ` be an automorphism of `G` that preserves `S`, acting on it through `σS`, and let
`A ⊆ S` be the split subtorus whose cocharacters are the `σS`-fixed cocharacters of `S`. This
module shows that, when every root of `S` pairs nontrivially with some fixed cocharacter, the
relative roots of `A` in `G` are finite in number and carry reflection data
(`RelativeRootReflectionData`): for each root `β` of `A` a coroot `β^∨ ∈ X_*(A)` with
`⟨β, β^∨⟩ = 2` and a point of `G` normalizing `A` that acts on `X^*(A)` by the reflection
`ψ ↦ ψ - ⟨ψ, β^∨⟩ β`.

This is the root-system input for the relative root datum of a twisted group in the sense of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §2.1: the roots of `A` are the nonzero restrictions of the roots of `S`. The
module does not use the classification of root systems: it chooses for each root of `A` a root
of `S` with maximal restriction, which makes all the roots of `S` with that restriction
pairwise orthogonal.

## Main declarations

All declarations are in the namespace `Langlands.GroupScheme.FixedSubtorusReflection`.

* `latticePairing_comp`, `character_ext`, `cocharacter_ext`: pulling a character back along a
  homomorphism of tori is adjoint to pushing cocharacters forward; on a split torus characters
  and cocharacters are determined by their pairings with each other.
* Transport along `σ` (hypothesis `s ≫ σ = σS ≫ s`):
  * `inv_comp_mem_relativeRoots`, `hom_comp_mem_relativeRoots`: `σS` permutes the relative
    roots of `s`;
  * `isNormalizingPoint_comp`, `transportPoint`, `weylAction_transportPoint`: moving a point
    normalizing `S` by `σ` gives a normalizing point whose automorphism of `S` is conjugated
    by `σS`;
  * `transportData D`: reflection data for `s` transported along `σ`;
  * `coroot_transport`: if all reflection data of `s` have the same coroots, the coroots are
    `σS`-equivariant: `(σS ≫ α)^∨ ≫ σS = α^∨`.
* Orthogonal sets of roots:
  * `latticePairing_coroot_eq_zero`: two distinct, non-opposite roots whose sum and difference
    are not roots are orthogonal. This is Mathlib's
    `RootPairing.pairing_eq_zero_of_add_notMem_of_sub_notMem` applied to the crystallographic
    root pairing `D.rootPairing` of the reflection data.
  * `weylAction_list_prod`, `weylAction_finset_prod`: the product of the reflection
    representatives of a finite set `O` of pairwise orthogonal roots acts on characters by
    `χ ↦ χ - Σ_{γ ∈ O} ⟨χ, γ^∨⟩ γ`.
  * `comp_normalizingAut_inv`, `latticePairing_coroot_finset`, `normalizingAut_inv_comp_inv`,
    `normalizingAut_hom_eq_inv`: dually, the induced automorphism of `S` acts on cocharacters by
    `ν ↦ ν - Σ_{γ ∈ O} ⟨γ, ν⟩ γ^∨`, and it is an involution.
* `exists_reflection_of_restrict R D hS hres0 hsum β`: for a split subtorus
  `R.hom : A → S` with a retraction (a `SplitSubtorusRetract L`), if no root of `S` restricts to
  zero on `A` (`hres0`) and, for every root `α` of `S`, the sum of the coroots of the roots with
  the same restriction as `α` lies in `L = X_*(A)` (`hsum`), then every root `β` of `A` has a
  coroot `c` with `⟨β, c⟩ = 2` and a normalizing point acting by `ψ ↦ ψ - ⟨ψ, c⟩ β`.
* `relativeRootReflectionData_of_restrict`: under the same hypotheses, the relative roots of `A`
  are finite and `A` has `RelativeRootReflectionData`.
* `mono_groupHom_comp`: `A → S → G` is a monomorphism.
* `fixedSubtorus_reflectionData hG hs σ σS hσ hL R hgen`: the main result. For a maximal split
  torus `s` of a connected reductive `G`, an automorphism `σ` with `s ≫ σ = σS ≫ s`, a
  sublattice `L` equal to the `σS`-fixed cocharacters (`hL`) realized by `R`, and the
  hypothesis `hgen` that every root of `S` pairs nontrivially with some element of `L`, the
  composite `A → S → G` is a monomorphism, its relative roots are finite, and it has reflection
  data.

## Proof of `exists_reflection_of_restrict`

Let `β` be a root of `A`. By `mem_roots_comp_iff`, `β` is the restriction of some root of `S`.
Choose a cocharacter `μ₀` of `A` with `⟨β, μ₀⟩ > 0`. Among the roots `γ` of `S` whose
restriction is a positive multiple of `β`, choose `α` maximizing `⟨γ|_A, μ₀⟩`; then
`α|_A = m • β` with `m > 0`, and no root of `S` restricts to `2 • α|_A`.

Let `O` be the set of roots of `S` with the same restriction as `α`. Two distinct roots
`γ, γ'` of `O` are orthogonal by `latticePairing_coroot_eq_zero`: they are not opposite
(their restrictions are equal and nonzero), `γ + γ'` is not a root (its restriction would be
`2 • α|_A`), and `γ - γ'` is not a root (its restriction is zero, excluded by `hres0`).

By `hsum`, `Σ_{γ ∈ O} γ^∨ = μ_O ≫ R.hom` for a cocharacter `μ_O` of `A`, and orthogonality gives
`⟨α|_A, μ_O⟩ = 2`. The product `n` of the reflection representatives of `O` induces an
involution of `S` which maps a cocharacter `μ` of `A` to `μ - ⟨α|_A, μ⟩ μ_O`, again a
cocharacter of `A`; via the retraction `R.retraction` it restricts to an involution `t` of `A`,
so `n` normalizes `A`. The coroot of `β` is `c = m • μ_O`: then
`⟨β, c⟩ = m ⟨β, μ_O⟩ = ⟨α|_A, μ_O⟩ = 2`, and on characters of `A`, `n` acts by
`ψ ↦ ψ ∘ t = ψ - ⟨ψ, c⟩ β`, checked by pairing with every cocharacter (`character_ext`).

## Proof of `fixedSubtorus_reflectionData`

Choose reflection data `D` for `s` (`relativeRootReflectionExistence`). By
`relativeRealCoroot`, the coroots of reflection data of `s` are unique and the roots are
finite. Apply `relativeRootReflectionData_of_restrict`:

* `hres0`: a root `γ` restricting to zero on `A` would pair to zero with every element of `L`,
  contradicting `hgen`.
* `hsum`: since `R.hom ≫ σS = R.hom`, the permutation `γ ↦ σS⁻¹ ≫ γ` of the roots preserves the
  set of roots with a given restriction to `A`, and by `coroot_transport` it carries coroots to
  coroots (`γ^∨ ≫ σS = (σS⁻¹ ≫ γ)^∨`). Hence the coroot sum over such a set is `σS`-fixed, so it
  lies in `L` by `hL`.
