# Surjectivity of `H¹(u → W, Z → G) → H¹(Γ, G/Z)` from Proposition 3.2

Module `Langlands.Endoscopy.Rigid.QuotientMapSurjective`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Proposition 3.6 (printed pp. 574–575): for a
finite central subgroup `Z ⊂ G` with quotient `Ḡ = G/Z`, the map
`a : H¹(u → W, Z → G) → H¹(Γ, Ḡ)` is surjective. The published proof covers abelian or connected
`G`; the proof formalized here is the direct argument of the author's errata
(`kaletha-errata-addenda-2024`, §3), valid for every affine algebraic group `G`. The
surjectivity statement is the first conjunct of the Library statement
`Langlands.Endoscopy.Rigid.QuotientMapStatement` (`CohomologyStatement.lean`).

The argument uses the surjectivity clause of Proposition 3.2 (every class in `H²(Γ, A)` for a
finite Galois module `A` is the image of an invariant algebraic homomorphism `u → A`). This file
does not prove that clause; every theorem below that needs it takes it as an explicit
hypothesis `hcm`, in the form of the first clause of the Library statement
`Langlands.Endoscopy.Rigid.ClassMapStatement`: for every finite abelian Galois module `A` with
locally constant orbit maps and every locally constant `2`-cocycle `c : Γ × Γ → A`
(`IsTwoCocycle`), there is an algebraic (`IsAlgebraicHom`), Galois-equivariant homomorphism
`φ : u(K) →* A` such that `c · (φ ∘ ξ)⁻¹` is a coboundary (`IsTwoCoboundary`). Here
`ξ σ τ = s σ · s τ · s(στ)⁻¹` is the factor set of a continuous section `s` of `W → Γ`.

## Main results

- `toQuotientH1_surjective`: the group-theoretic form. Let `K/F` be Galois, `Γ = Gal(K/F)`,
  `W` an extension of `Γ` by `u(K)` (`UExtension F K`) with a continuous section `s`
  (`proj ∘ s = id`) and factor set `ξ`, and assume `hcm` for `ξ`. Let `G` be a group with a
  distributive `Γ`-action whose orbit maps `σ ↦ σ • g` are locally constant, `Z ⊆ G` a finite,
  central, Galois-stable subgroup, and `q : G →* Q` a surjective Galois-equivariant homomorphism
  with kernel `Z`. Then every class of `H¹(Γ, Q)` with a locally constant representative
  (`LocallyConstantH1`) is the image under `toQuotientH1 W q _ _` of a class in
  `RigidH1 W G Z`.
- `schemeToQuotient_surjective`: the same for group schemes over `F` with `K` a separable
  closure of `F`: `G` affine and locally of finite type, `z : Z ⟶ G` central with `Z` finite
  over `F`, and `q : G ⟶ Q` surjective on `K`-points with kernel `pointSubgroup K z` on
  `K`-points. The map is `schemeToQuotient W z q _ : SchemeRigidH1 W z → H¹(Γ, Q(K))`.
- `quotientMap_surjective_of_classMap`: the first conjunct of `QuotientMapStatement`, with the
  quantifiers and hypotheses of that statement (`IsLocalInvariant F K inv`, `W.IsCanonical inv`),
  assuming as `hcm` the first clause of `ClassMapStatement` with the quantifiers of that
  statement. The section `s` and factor set `ξ` are those that `W.IsCanonical inv` provides.

## Auxiliary results

- `finite_levelU`: each level `u_{E/F,n}(K)` (`LevelU i`) is finite, being a quotient of
  `R_{E/F}[n](K)`, a set of maps from the finite group `Γ_{E/F}` to the finite group `μ_n(K)`.
- `compactSpace_U`: `u(K)` is compact, as a closed subgroup (compatibility under the transition
  maps is a closed condition) of the product of the finite discrete levels.
- `UExtension.isClosedEmbedding_incl`: `u(K) → W` is a closed embedding (a continuous injection
  from a compact space into a Hausdorff space).
- `UExtension.exists_decomposition`: for a continuous section `s`, every `w ∈ W` is
  `incl (e w) · s (proj w)` for a continuous `e : W → u(K)`. The element `w · s(proj w)⁻¹` lies
  in the kernel of `proj`, which is the image of `incl`; continuity of `e` follows because `incl`
  is an embedding.
- `UExtension.decomposition_mul`: `e (v w) = e v · (proj v • e w) · ξ (proj v) (proj w)`, from
  `conj_incl` (conjugation by `w` on `u(K)` is the action of `proj w`) and injectivity of `incl`.
- `UExtension.decomposition_incl`: `e (incl x) = x · ξ(1, 1)⁻¹`.
- `UExtension.cocycle_of_decomposition`: for an equivariant `φ : u(K) →* G` with central
  values and a cochain `ζ : Γ → G` with `ζ σ · σ(ζ τ) · ζ(στ)⁻¹ = φ (ξ σ τ)`, the function
  `w ↦ φ (e w) · ζ (proj w)` is a `1`-cocycle of `W`. This is the cocycle `x ⊠ σ ↦ φ(x) ζ(σ)` of
  the errata, written through the decomposition `e`.
- `UExtension.cocycle_of_decomposition_incl`: the restriction of this cocycle to `u(K)` is `φ`
  (the coboundary condition at `(1, 1)` gives `ζ 1 = φ (ξ 1 1)`, which cancels the factor
  `ξ(1, 1)⁻¹` of `decomposition_incl`).
- `twist_central`: for central `x₂, x₃`,
  `x₁⁻¹ g₁ · x₂⁻¹ g₂ · (x₃⁻¹ g₃)⁻¹ = (x₂ x₃⁻¹ x₁)⁻¹ · g₁ g₂ g₃⁻¹`.
- `continuous_levelProj`: the projections `u(K) → u_{E/F,n}(K)` are continuous.

## Proof of `toQuotientH1_surjective`

Let `y : Γ → Q` be a locally constant `1`-cocycle.

1. *Lift.* `ż = surjInv q ∘ y` is a locally constant cochain `Γ → G` with `q ∘ ż = y`.
2. *The obstruction.* `α σ τ = ż σ · σ(ż τ) · ż(στ)⁻¹` is killed by `q` (cocycle identity of
   `y` and equivariance of `q`), so it takes values in `Z`. It is locally constant on `Γ × Γ`:
   the term `σ(ż τ)` is locally constant near `(σ₀, τ₀)` because `ż` is constant near `τ₀` and
   the orbit map of `ż τ₀` is constant near `σ₀`. It satisfies the `2`-cocycle identity
   because `σ(α τ ρ)` is central, so it may be conjugated by `ż σ` before expanding.
3. *Proposition 3.2.* `Z` is made a finite abelian group (it is central) with the Galois action
   restricted from `G`, and `α` is a `Z`-valued `2`-cocycle `c`. The hypothesis `hcm` gives an
   algebraic equivariant `φ : u(K) →* Z` and a locally constant `b : Γ → Z` with
   `c σ τ · φ(ξ σ τ)⁻¹ = σ(b τ) · b(στ)⁻¹ · b σ`.
4. *The twisted lift.* `ζ σ = (b σ)⁻¹ · ż σ` satisfies
   `ζ σ · σ(ζ τ) · ζ(στ)⁻¹ = φ (ξ σ τ)` in `G`: by `twist_central` (the values of `b` and their
   translates are central) the left side is `(σ(b τ) · b(στ)⁻¹ · b σ)⁻¹ · α σ τ`, which is
   `φ (ξ σ τ)` by step 3.
5. *The rigid cocycle.* With `e` from `exists_decomposition` and `φ` composed into `G`,
   `z w = φ (e w) · ζ (proj w)` is a `1`-cocycle of `W` (`cocycle_of_decomposition`) whose
   restriction to `u(K)` is the algebraic homomorphism `φ` with values in `Z`
   (`cocycle_of_decomposition_incl`). It is locally constant: `φ = ψ ∘ levelProj i` for a
   finite level, `levelProj i ∘ e` is continuous into a discrete group, and `ζ ∘ proj` is
   locally constant since `b`, `ż` are and `proj` is continuous. So `z` is a rigid cocycle
   (`IsRigidCocycle W G Z`).
6. *Its image.* `toQuotientH1` sends the class of `z` to the class of
   `σ ↦ q (z (s' σ))` for the section `s' = surjInv proj` it uses. As `q` kills
   `φ (e (s' σ))` and `b σ`, this is `q (ż σ) = y σ`, so the two classes agree.

## Proof of `schemeToQuotient_surjective`

This is `toQuotientH1_surjective` for `G(K)`, the subgroup `Z := pointSubgroup K z` (the
image of `Z(K)` in `G(K)`) and `q` on `K`-points. The hypotheses are supplied as follows:
`Z(K)` is finite for `Z` finite over `F`
(`Langlands.AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite`), so its image is
finite; the orbit maps on `G(K)` are locally constant (`QuotientMap.smul_isLocallyConstant` of
`Langlands.Endoscopy.Rigid.QuotientMapFibre`); the image is central (`pointSubgroup_le_center`)
and Galois-stable (`smul_mem_pointSubgroup`); and `q` on `K`-points is equivariant
(`affinePointsTarget_smul`). Using the image of `Z(K)` rather than `Z(K)` itself as the
coefficient module of Proposition 3.2 avoids any use of injectivity of `z` on `K`-points.
