# Proof of the exactness of the Jacquet module

The theorem `jacquetModuleExactness` proves `JacquetModuleExactnessStatement`: if `Y` is a
`(𝔤_ℂ, K)`-module that is finitely generated over `U(𝔫_ℂ)` and `f : X → Y` is an injective
intertwiner, every `λ ∈ X.jacquetModule P` is `μ ∘ f` for some `μ ∈ Y.jacquetModule P`.
It uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source

Wallach, *Real Reductive Groups I* (1988), proof of Theorem 4.1.5 (2), printed p. 111. The
Artin–Rees property of `𝔫U(𝔫)` (Proposition 0.6.4, printed p. 15) gives `p` with
`𝔫^{p+k} B ∩ A ⊆ 𝔫^k A` for a submodule `A` of a module `B` finitely generated over `U(𝔫)`,
and a form on `A` vanishing on `𝔫^k A` then extends to a form on `B` vanishing on
`𝔫^{p+k} B`. The Lean proof follows this argument. It takes the Artin–Rees property from
`nilpotentArtinRees` (module `Langlands.Algebra.NilpotentArtinReesProof`), which proves
`NilpotentArtinReesStatement` for a finite-dimensional nilpotent Lie algebra `L` over a field
and an `L`-module that is the Lie span of a finite set, in the form
`𝔫^{p+j} M' ∩ N = 𝔫^j (𝔫^p M' ∩ N)` for every Lie submodule `N` and every `j`.

## The argument

The module `Langlands.Representation.RealReductive.JacquetModuleExactnessProof` contains the
following steps.

1. **Lower central series.** `lcs_mono`: `N ≤ N'` gives `𝔫^j N ≤ 𝔫^j N'`.
   `lcs_map_top_le`: for a morphism of Lie modules `f : M → M'`, `𝔫^j f(M) ≤ f(𝔫^j M)`.
   Here `𝔫^j N` is `N.lcs j`, the `j`-th term of the lower central series of a Lie
   submodule.
2. **Extension of forms** (`exists_dual_extension`). Let `L` be a finite-dimensional
   nilpotent Lie algebra over a field `k`, `f : M → M'` an injective morphism of `L`-modules,
   `M'` the Lie span of a finite set, and `l` a linear form on `M` vanishing on `𝔫^j M`.
   Artin–Rees for the image `f(M)` gives `p` with
   `𝔫^{p+j} M' ∩ f(M) = 𝔫^j (𝔫^p M' ∩ f(M))`, which lies in `𝔫^j f(M)` by `lcs_mono` and
   then in `f(𝔫^j M)` by `lcs_map_top_le`. With `A = 𝔫^{p+j} M'` and
   `g : M → M'/A` the composite of `f` with the quotient map, every `x ∈ ker g` has
   `f x ∈ A ∩ f(M) ⊆ f(𝔫^j M)`, so `x ∈ 𝔫^j M` by injectivity of `f` and `l x = 0`. Hence `g`
   induces an injective map `ḡ : M/ker g → M'/A` and `l` a form `l̄` on `M/ker g`. A left
   inverse `h` of `ḡ` (`LinearMap.exists_leftInverse_of_injective`, linear algebra over a
   field) gives `μ = l̄ ∘ h ∘ (M' → M'/A)`, which vanishes on `A` and satisfies `μ ∘ f = l`.
3. **`𝔫_ℂ` acting on a `(𝔤_ℂ, K)`-module.** `GKModule.nilradicalLieRingModule` and
   `GKModule.nilradicalLieModule` restrict the action of `𝔤_ℂ` to `P.complexNilradical`,
   and are local instances. `GKModule.nilradicalPower_eq_lcs`: the subspaces
   `Z.nilradicalPower P k` (module `Langlands.Representation.RealReductive.ComplexNilradical`)
   are the terms of the lower central series of `Z` as an `𝔫_ℂ`-module, by induction on `k`
   from `LieSubmodule.lieIdeal_oper_eq_linear_span'`.
   `GKModule.exists_lieSpan_eq_top`: a module finitely generated over `U(𝔫_ℂ)`
   (`IsNilradicalFinitelyGenerated`) is the Lie span of a finite set, since the
   `U(𝔫_ℂ)`-span of a set lies in its Lie span (`lift_toEnd_mem`).
   `GKModule.nilradicalLieModuleHom`: an intertwiner is a morphism of `𝔫_ℂ`-modules.
4. **Main theorem.** `𝔫_ℂ` is nilpotent (`ParabolicPair.isNilpotent_complexNilradical`,
   module `Langlands.Representation.RealReductive.ComplexNilradicalNilpotent`) and finite
   dimensional. The annihilators of the `𝔫^k X` increase with `k`, so
   `λ ∈ X.jacquetModule P = ⨆ k, (𝔫^k X)^⊥` vanishes on some `𝔫^j X`
   (`Submodule.mem_iSup_of_directed`). Step 2, applied to the `𝔫_ℂ`-morphism `f` and the
   finite generating set of `Y` from step 3, gives `p` and `μ` vanishing on `𝔫^{p+j} Y` with
   `μ ∘ f = λ`, and `μ ∈ (𝔫^{p+j} Y)^⊥ ⊆ Y.jacquetModule P`.
