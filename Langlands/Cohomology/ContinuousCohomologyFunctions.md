# Continuous cohomology through homogeneous cochain functions

`Langlands/Cohomology/ContinuousCohomologyFunctions.lean`, namespace `Langlands.HomogeneousCochain`.

Mathlib defines `continuousCohomology n X`, for a topological representation `X : TopRep k G`
of a topological group `G`, as the cohomology of the invariants of the standard resolution,
whose terms `resolutionX X m` are the iterated continuous maps `C(G, C(G, … C(G, X)))`. This
file uncurries these terms to the continuous functions `C(G^m, X)` and reads off two facts
used to compute continuous cohomology by hand: a vanishing criterion in degrees `≥ 1` and the
description of `H¹` for a trivial action as the continuous characters. The coefficient ring
`k : Type u` and the group `G : Type v` may lie in different universes, and the
representation is `TopRep.{max v w} k G`, the universe convention of Mathlib's
`continuousCohomology.{u, v, w}`; the results are stated for `continuousCohomology.{u, v, w}`. The uncurrying is the one of the Library module
`Langlands/Cohomology/Profinite/Comparison/Continuous.lean`, where `k` and `G` lie in one
universe; it is repeated here in the more general setting. Mathlib defines the standard
resolution for an arbitrary topological group. Throughout this file `G` is a locally compact
topological group. Local compactness is used only for the uncurrying: `Homeomorph.curry`,
`C(X × Y, Z) ≃ₜ C(X, C(Y, Z))`, requires `X` and `Y` to be locally compact.

## Declarations

- `finConsHomeomorph m : G × G^m ≃ₜ G^(m+1)`, `(g, x) ↦ Fin.cons g x`.
- `nestedHomeomorph X m : resolutionX X m ≃ₜ C(Fin m → G, X)`, defined by recursion on `m`
  through currying; `nestedHomeomorph_zero_apply`, `nestedHomeomorph_succ_apply` (the first
  argument is consumed first), `nestedHomeomorph_add`, `nestedHomeomorph_smul`, and the linear
  equivalence `nestedLinearEquiv X m`.
- `nestedHomeomorph_ρ_apply`: the action of `g` on the resolution becomes
  `F ↦ (x ↦ g • F (g⁻¹ * x))`, with the diagonal multiplication on `G^m`.
- `nestedHomeomorph_d_apply'` and `nestedHomeomorph_d`: the differential of the standard
  resolution becomes the deletion differential `d` of
  `Langlands/Cohomology/HomogeneousCochainFunctions.lean`,
  `(d n F) x = ∑ i, (-1) ^ i • F (x ∘ Fin.succAbove i)`.
- `additiveAction X g`: the action of `g` on `X` as an additive map.
- `isEquivariant_nestedHomeomorph`, `nestedHomeomorph_symm_mem_invariants`: an element of the
  resolution is invariant exactly when its uncurried function is equivariant,
  `F (g * x) = g • F x`.
- `subsingleton_continuousCohomology_succ` (vanishing criterion): if every continuous equivariant
  function `F : C(Fin (n + 2) → G, X)` with `d (n + 1) F = 0` is `d n E` for a continuous
  equivariant `E : C(Fin (n + 1) → G, X)`, then `continuousCohomology (n + 1) X` is a
  subsingleton.
- `mem_ker_d_iff`: an invariant cochain of degree `n + 1` is a cocycle of Mathlib's complex
  `homogeneousCochains X` exactly when its uncurried function is killed by `d (n + 1)`.
- `d_one_apply`, `cocycle_two`: in degree one, `(d 1 F) (x₀, x₁, x₂) = F (x₁, x₂) - F (x₀, x₂) +
  F (x₀, x₁)`, and the resulting cocycle identity.

For a representation with trivial action (hypothesis `hX : ∀ g v, X.ρ g v = v`):

- `eq_of_isEquivariant_trivial`: an equivariant function is invariant under diagonal left
  multiplication.
- `homogeneousCochains_d_zero_one`: the differential from degree `0` to degree `1` of
  `homogeneousCochains X` is zero, since invariant cochains of degree `0` are constant.
- `oneIsoKer hX : continuousCohomology 1 X ≅ TopModuleCat.ker ((homogeneousCochains X).d 1 2)`.
- `kerCharacter hX σ : G →ₜ* Multiplicative X`, the character `g ↦ F (1, g)` of the cocycle `F`
  underlying `σ`; `characterCochain X χ`, the cochain `(x₀, x₁) ↦ χ (x₀⁻¹ x₁)` of a continuous
  character, with `characterCochain_apply`, `isEquivariant_characterCochain`,
  `d_characterCochain`; `kerOfCharacter hX χ`, the corresponding element of the kernel.
- `kerAddEquiv hX`: these two maps are inverse additive equivalences between the kernel of the
  differential in degree `1` and `Additive (G →ₜ* Multiplicative X)`.
- `oneAddEquivOfTrivial hX : continuousCohomology 1 X ≃+ Additive (G →ₜ* Multiplicative X)`:
  for a trivial action, continuous `H¹` is the group of continuous homomorphisms `G → X`
  (the classical description of `H¹` with trivial coefficients).

## Proofs

`nestedHomeomorph_d_apply'` is proved by induction on `m` from Mathlib's recursive formula for
the differential of the standard resolution (`TopRep.hom_d_succ`, `d (m + 1) a = a - d m (a ·)`
evaluated at the first argument), splitting off the face `i = 0` with `Fin.sum_univ_succ`.

For the vanishing criterion, exactness of `homogeneousCochains X` at `n + 1` is tested after the
faithful forgetful functor `TopModuleCat k ⥤ ModuleCat k`, where it is the elementwise statement
`ShortComplex.moduleCat_exact_iff`; a cocycle is transported to a continuous equivariant function
by `nestedHomeomorph`, the hypothesis gives `E`, and `nestedHomeomorph_symm_mem_invariants` turns
`E` back into an invariant cochain whose differential is the cocycle. The homology object is
then zero (`exactAt_iff_isZero_homology`), and its underlying module is a subsingleton.

For `H¹`, `homogeneousCochains_d_zero_one` identifies the homology in degree `1` with the cycles
(`isoHomologyπ`), which are the topological kernel (`TopModuleCat.isLimitKer`). A cocycle `F`
invariant under diagonal multiplication satisfies `F (x₀, x₁) = F (1, x₀⁻¹ x₁)`, and the cocycle
identity at `(1, g, g g')` makes `g ↦ F (1, g)` a homomorphism; conversely `characterCochain`
inverts this.

The homeomorphism for adjoining the first coordinate is `Langlands.ProfiniteCohomology.finConsHomeomorph`.
