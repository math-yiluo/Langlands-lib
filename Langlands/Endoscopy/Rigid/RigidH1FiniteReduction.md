# Kaletha's Lemma 3.4 from Borel–Serre for inner forms

`rigidH1FiniteReduction` proves [`RigidH1FiniteReductionStatement`](RigidH1FiniteReductionStatement.md): Borel–Serre for inner forms, [`InnerFormH1FiniteStatement`](../LocalDuality/InnerFormH1FiniteStatement.md), implies Kaletha's Lemma 3.4 (*Rigid inner forms of real and p-adic groups*, 2016), `RigidH1FiniteStatement`: `H¹(u → W, Z → G)` is finite.

The proof also uses the surjectivity of the projections `u → u_{E/F,n}` on `K`-points. This is `LevelProjSurjectiveStatement` in [`InnerTwistStatement`](InnerTwistStatement.md), proved as `levelProjSurjective` in [`LevelProjSurjectiveProof`](LevelProjSurjectiveProof.md). `rigidH1Finite_of_levelProjSurjective` derives `RigidH1FiniteReductionStatement` from `LevelProjSurjectiveStatement`, and `rigidH1FiniteReduction` applies it to `levelProjSurjective`.

Kaletha's argument has two steps. `Hom(u, Z)^Γ` is finite, and each fibre of the restriction map `H¹(u → W, Z → G) → Hom(u, Z)^Γ` injects into the `H¹` of a twisted Galois action on `G(K)`. The Lean proof follows these steps with abstract coefficients: `G` is a group with a distributive action of `Γ = Gal(K/F)`, and `Z ≤ G` is a finite, central, `Γ`-stable subgroup.

## Levels

`Level.join i j` is the level `(E E'/F, n m)`, built from the meet of the two open subgroups and the product of the orders. It refines both `i` and `j` (`Level.le_join_left`, `Level.le_join_right`), and the order is transitive (`Level.le_trans`). By induction on a finset, finitely many levels have a common refinement (`Level.exists_ge`).

## Equivariant homomorphisms out of `u_{E/F,n}`

For `a ∈ Γ/Γ_E` and `c ∈ μ_n(K)`, `levelSingle i a c` is the element of `R_{E/F}[n](K)` with value `c` at `a` and `1` elsewhere (`Pi.mulSingle`). The Galois action moves it to `levelSingle i (σ a) (σ c)` (`levelRAction_levelSingle`). Every element is the product of its values placed one at a time (`prod_levelSingle`). `levelSingleHom i a` is the homomorphism `μ_n(K) → R_{E/F}[n](K)`, `c ↦ levelSingle i a c`.

`levelR_hom_ext`: let `ζ` generate `μ_n(K)`. Two `Γ`-equivariant homomorphisms out of `R_{E/F}[n](K)` that agree at `levelSingle i 1 ζ` are equal. They agree on every `levelSingle i 1 c`, because these are powers of `levelSingle i 1 ζ`. They agree on `levelSingle i σ c` by equivariance, because `levelSingle i σ c = σ · levelSingle i 1 (σ⁻¹ c)`. Finally they agree on products of such elements. `levelU_hom_ext` passes this to the quotient `u_{E/F,n}(K)` (`QuotientGroup.monoidHom_ext`). This is the Shapiro-type fact in Kaletha's proof: a Galois-equivariant homomorphism `u_{E/F,n} → Z` is determined by one value in `Z(K)`.

## Finiteness of `Hom(u, Z)^Γ`

`finite_invariantHom` assumes every `levelProj i` is surjective and `Z` is finite. It then proves `InvariantHom F K Z` finite. The proof is by contradiction. Suppose the set is infinite and take `|Z| + 1` distinct invariant algebraic homomorphisms. Each factors through some level, and `Level.exists_ge` gives a common level `j`. Through `transitionU`, each then factors as `ψ ∘ levelProj j`. The homomorphism `ψ` is Galois-equivariant because `levelProj j` is surjective. `μ_n(K)` is a finite subgroup of `Kˣ`, so it is cyclic; let `ζ` generate it, and choose `x₀ ∈ u(K)` over the class of `levelSingle j 1 ζ`. By `levelU_hom_ext`, `φ ↦ φ(x₀) ∈ Z` is injective on the chosen homomorphisms. This contradicts `|Z| + 1 > |Z|`.

## The fibres of restriction

Fix a rigid cocycle `z₀`. Two points of `W` over the same `σ ∈ Γ` differ by an element of `u` (`UExtension.eq_incl_mul_of_proj_eq`). Their `z₀`-values therefore differ by a central element of `Z` (`rigidCocycle_eq_mul_of_proj_eq`). So the class of `z₀(w)` modulo `Z` depends only on `σ` (`twistClass`). `twistLift W z₀` lifts this class to a function `Γ → G` with `twistLift(proj w) ≡ z₀(w)` mod `Z` (`twistLift_proj`).

- `twistLift` is locally constant (`isLocallyConstant_twistLift`). The map `W → Γ` is a continuous surjection from a compact space onto a Hausdorff space, hence a quotient map (`UExtension.isLocallyConstant_of_comp_proj`).
- The defect `c(στ)⁻¹ c(σ) σ(c(τ))` of `c = twistLift W z₀` lies in `Z` (`twistLift_defect`).
- Conjugation by `c(proj w)` equals conjugation by `z₀(w)` (`twistLift_conj`), since `Z` is central.

Let `z` be a rigid cocycle with the same restriction to `u` as `z₀`. The difference `w ↦ z(w) z₀(w)⁻¹` (`cocycleDiff`) is invariant under left multiplication by `u` (`cocycleDiff_incl_mul`). It therefore descends to `galoisDiff W z z₀ : Γ → G` (`galoisDiff_proj`). This function is locally constant (`isLocallyConstant_galoisDiff`). It is a `1`-cocycle for the twisted action `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` (`galoisDiff_cocycle`). Two such `z`, `z'` are cohomologous as rigid cocycles when their differences are cohomologous to the same function `r` for the twisted action (`rigidSetoid_of_galoisDiff`). This is the twisting bijection of Serre, *Galois cohomology*, I.5.3, Proposition 35, restricted to one fibre.

`finite_rigidH1_of_twisted` assumes `Z` finite, the projections surjective, and finiteness of twisted `H¹` in the form of `InnerFormH1FiniteStatement`'s conclusion: finitely many representatives `r 0, …, r (n - 1)` for every `c` with central defect. It proves `RigidH1 W G Z` finite. The base `InvariantHom F K Z` is finite by `finite_invariantHom`. In each nonempty fibre, fix a point `x₀`, apply the hypothesis to `c = twistLift` of a representative of `x₀`, and send a class to the index of a representative cohomologous to its `galoisDiff`. By `rigidSetoid_of_galoisDiff` this map is injective. `Equiv.sigmaFiberEquiv` then shows `RigidH1 W G Z` is finite.

## The scheme-theoretic statement

`rigidH1Finite_of_levelProjSurjective` applies `finite_rigidH1_of_twisted` to `G(K)` and the subgroup `pointSubgroup K z`, the image of `Z(K)`. That subgroup is central and Galois-stable (`pointSubgroup_le_center`, `smul_mem_pointSubgroup`). It is finite because `Z(K)` is finite for a finite `F`-group scheme `Z` (`PointTopology.finite_ringPoint_of_isFinite`, module `Langlands.GroupScheme.Rational.FiniteQuotientCompactness`). The hypothesis `IsLocalInvariant` gives the disjunction of local-field cases taken by `InnerFormH1FiniteStatement`. It also gives the characteristic `0` that `LevelProjSurjectiveStatement` assumes.
