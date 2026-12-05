# Automorphic forms and smooth functions of a central character in relative cohomology

The module `Langlands.Shimura.PEL.HarrisCMAutomorphicSmoothLevelStatement` defines the map on
relative Lie algebra cohomology induced by the inclusion of automorphic forms of a central
character into smooth functions of that central character, at a level of `GG(𝔸_f)`, and one
proposition, `CMHarrisAutomorphicSmoothLevelStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states the proposition and does not prove
it.

## Variables

The data are those of `Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement`, in the
same order: a central simple unitary datum `D` of rank `r + 1` over the CM field `F` with
totally real subfield `E` and algebra `A` (finite-dimensional over `ℚ`), Harris's signature
charts `C` for the section `harrisCMSection E (algebraMap L F) τ₀`, a number field `K`, a
`K`-vector space `W` and an algebraic representation
`ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` of the similitude group `GG`
of `D.rationalInvolution`. The proposition has the instance binders `[IsScalarTower E F A]` and
`[Module.Finite K W]`.

## The map

Write `z = D.positiveRealScalarStabilizer C` for the positive real scalars `ℝ_{>0}` inside
`K∞ = D.archimedeanCentralizer C`, `𝔤_ℂ = D.complexLieAlgebra`, and fix an algebra structure of
`ℂ` over `K`. For `χ : positiveRealScalars →* ℂˣ`:

- `𝒜_χ = D.automorphicCharacterForms C z χ` are the automorphic forms on which `ℝ_{>0}` acts
  through `χ`, with the actions of `K∞`, `𝔤_ℂ` and `GG(𝔸_f)` of the module
  `Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter`;
- `C^∞_χ = D.rationalCharacterFunctions C z χ` are the smooth `GG(ℚ)`-invariant functions on
  which `ℝ_{>0}` acts through `χ`, with the actions of the module
  `Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions`, and
  `D.automorphicToRationalCharacter C z χ : 𝒜_χ → C^∞_χ` is the inclusion, which intertwines the
  three actions;
- `W_{χ⁻¹} = D.coefficientCharacterVectors C z χ⁻¹ ρ` are the vectors of `ℂ ⊗_K W` on which
  `ℝ_{>0}` acts through `χ⁻¹`, with the actions of `K∞` and `𝔤_ℂ`.

`cmHarrisAutomorphicSmoothCharacterMap D C ρ χ i U`, for a subgroup `U` of `GG(𝔸_f)`, is the map

  `H^i(𝔤_ℂ, K∞; 𝒜_χ^U ⊗ W_{χ⁻¹}) → H^i(𝔤_ℂ, K∞; (C^∞_χ)^U ⊗ W_{χ⁻¹})`

induced by the inclusion, `fixedLevelIntertwinerCohomology` of the module
`Langlands.Shimura.LevelRelativeCohomologyIntertwiner` for the Harish-Chandra pair
`D.archimedeanPair C`. The presheaf `cmHarrisAutomorphicCharacterLevelCohomology D C ρ χ i` is
defined on compact open levels only: for a compact open level `L`, the source of the map at
`L.subgroup` is the value of `cmHarrisAutomorphicCharacterLevelCohomology D C ρ χ i` at `op L`.

## The statement

`CMHarrisAutomorphicSmoothLevelStatement D C ρ` says: if `D` is a division algebra
(`D.IsDivision`), then for every algebra structure of `ℂ` over `K`, every `χ`, every compact open
level `U` of `GG(𝔸_f)` and every degree `i`, the map
`cmHarrisAutomorphicSmoothCharacterMap D C ρ χ i U.subgroup` is bijective.

## Source and derivation

The statement is derived; no source states it in this form. Borel and Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed., §VII.5
(printed pp. 147–148), consider a Lie group `G` with finitely many components, a maximal compact
subgroup `K`, a discrete cocompact subgroup `Γ` and a finite-dimensional `G`-module `E`. There
`L²(Γ\G)` is the Hilbert direct sum of irreducible unitary representations `H_π` with finite
multiplicities `m(π, Γ)`, and `C^∞(Γ\G)` is its space of smooth vectors (§VII.5.1). The proof
of Theorem VII.5.2 shows that in `H^*(𝔤, K; C^∞(Γ\G) ⊗ E)` the coefficients may be replaced by
the algebraic direct sum of the `m(π, Γ) H_π^∞`, as in the proof of Theorem VII.3.2, and then by
the algebraic direct sum of their spaces of `K`-finite vectors (I.2.2). Harris and Taylor, *The Geometry and Cohomology of
Some Simple Shimura Varieties* (2001), §III.2, printed p. 103, state Matsushima's formula for the
direct limit over levels, with the automorphic multiplicities. It motivates the statement for one
compact open level `U`, which is derived as follows.

Write `G = GG(ℝ)`, `ν` for the similitude factor, `A∞ = ℝ_{>0}` for the positive real scalars,
so that `ν(a) = a²`, and `G⁺ = {g ∈ G : ν(g) > 0}`, a normal subgroup of index at most two that
contains `K∞`. The map `g ↦ (√ν(g), g/√ν(g))` identifies `G⁺` with `A∞ × G¹`, where
`G¹ = ker ν` is the norm-one group. Then `K∞ = A∞ × (K∞ ∩ G¹)`, and `K∞ ∩ G¹`, the centralizer
in `G¹` of the distinguished homomorphism, is a maximal compact subgroup of `G¹`.

1. Characters that do not occur. If `C^∞_χ ≠ 0`, choose `f ∈ C^∞_χ` and a point `p` with
   `f(p) ≠ 0`. Then `χ(a) = f(p a)/f(p)` is smooth in `a ∈ A∞`, so `χ(a) = a^t` for some
   `t ∈ ℂ`. Otherwise `C^∞_χ = 0`, hence `𝒜_χ = 0`, both cohomology spaces vanish and the map is
   bijective.
2. Removing the central character. For `χ(a) = a^t`, let `λ = |ν|^{t/2}`, a character of
   `GG(𝔸)` built from the adelic absolute value. It is trivial on `GG(ℚ)` by the product formula
   and on compact subgroups of `GG(𝔸_f)`, smooth on `G`, and `λ(a) = a^t = χ(a)` on `A∞`.
   Multiplication by `λ⁻¹` maps `C^∞_χ` onto the `A∞`-invariant functions `C^∞_1` and `𝒜_χ`
   onto `𝒜_1`: it preserves `GG(ℚ)`-invariance, invariance under compact open levels, right
   `K∞`-finiteness and `Z(𝔤_ℂ)`-finiteness. Write `T` for this multiplication and
   `R(h) f (x) = f(x h)` for right translation. For `h ∈ GG(𝔸_f)` one has
   `R(h) T = λ(h)⁻¹ T R(h)`, so `T` does not commute with all finite-adelic translations; since
   `λ` is trivial on `U`, it commutes with those by `U` and maps `U`-fixed vectors to `U`-fixed
   vectors. On `G` it changes the right actions of `K∞` and `𝔤_ℂ` by the character `λ⁻¹` and its
   differential. Hence `f ⊗ w ↦ λ⁻¹ f ⊗ w` identifies `(C^∞_χ)^U ⊗ W_{χ⁻¹}` with
   `(C^∞_1)^U ⊗ E'` and `𝒜_χ^U ⊗ W_{χ⁻¹}` with `𝒜_1^U ⊗ E'`, as `(𝔤_ℂ, K∞)`-modules. Both
   identifications are multiplication by `λ⁻¹` on functions, so they carry the inclusion for `χ`
   at the level `U` to the inclusion for the trivial character. Here `E'` is `W_{χ⁻¹}` with the
   action of `G` twisted by `λ`, a finite-dimensional representation of `G` on which `A∞` acts
   trivially. The statement concerns one level at a time, so the factor `λ(h)⁻¹` plays no role;
   the maps between levels in `cmHarrisAutomorphicCharacterLevelCohomology` use the equivariance
   of the untwisted inclusion under all of `GG(𝔸_f)`.
3. Splitting the real components. For a division algebra `GG(ℚ) A∞ \ GG(𝔸)` is compact, so
   `GG(ℚ)` has finitely many orbits on `G/G⁺ × GG(𝔸_f)/U`. Choose representatives
   `(ε_j G⁺, g_j U)` and put `Γ_j = ε_j⁻¹ (GG(ℚ) ∩ G⁺ ∩ g_j U g_j⁻¹) ε_j`. Then
   `g ↦ GG(ℚ) (ε_j g, g_j) U` identifies `GG(ℚ) \ GG(𝔸) / U` with `⊔_j Γ_j \ G⁺`, compatibly
   with right translation by `G⁺ ⊇ K∞`. A rational multiplier that is a unit at every finite
   place and positive is `1`, so `Γ_j ⊆ G¹`; it is discrete, and cocompact in `G¹` by the
   compactness above. Thus, as `(𝔤_ℂ, K∞)`-modules, the `U`-fixed vectors of `C^∞_1` are
   `⊕_j C^∞(Γ_j \ G¹)` and those of `𝒜_1` are the sum over `j` of the `(K∞ ∩ G¹)`-finite,
   `Z(𝔤¹_ℂ)`-finite smooth functions on `Γ_j \ G¹`.
4. Applying Theorem VII.5.2. On modules on which `A∞` acts trivially, the relative cochains of
   `(𝔤_ℂ, K∞)` are those of `(𝔤¹_ℂ, K∞ ∩ G¹)`, since the Lie algebra of `A∞` lies in that of
   `K∞` and `𝔤/𝔨 = 𝔤¹/(𝔨 ∩ 𝔤¹)`. Since `G¹` is reductive, the `(K∞ ∩ G¹)`-finite,
   `Z(𝔤¹_ℂ)`-finite smooth functions on `Γ_j \ G¹` are exactly the algebraic direct sum of the
   `(K∞ ∩ G¹)`-finite vectors of the summands `m(π, Γ_j) H_π` of §VII.5.1. Such a function `f`
   is annihilated by an ideal `J` of finite codimension of `Z(𝔤¹_ℂ)`. Its component in the
   `π`-isotypic summand is again `(K∞ ∩ G¹)`-finite and annihilated by `J`, on which `Z(𝔤¹_ℂ)`
   acts through the infinitesimal character of `π`. So only summands whose infinitesimal
   character is one of the finitely many characters of `Z(𝔤¹_ℂ)` vanishing on `J` contribute. By
   Harish-Chandra's theorem, recalled in Borel–Wallach I.5.5(c) (printed p. 18), only finitely
   many irreducible admissible `(𝔤¹, K∞ ∩ G¹)`-modules have a given infinitesimal character, and
   the multiplicities are finite, so `f` lies in a finite sum of summands. Conversely, a finite
   sum of `K`-finite vectors of irreducible summands is `K`-finite and `Z(𝔤¹_ℂ)`-finite. For each
   `j`, the proof of Theorem VII.5.2 for `G¹`, its maximal compact subgroup `K∞ ∩ G¹`, the
   cocompact subgroup `Γ_j` and the `G¹`-module `E'` therefore shows that the inclusion of these
   functions into `C^∞(Γ_j \ G¹)` induces an isomorphism on
   `H^*(𝔤¹_ℂ, K∞ ∩ G¹; - ⊗ E')`. Summing over `j` and undoing step 2 gives the statement.

The division hypothesis enters in step 3. This is the second of the two analytic inputs of
`CMHarrisBettiLevelMatsushimaStatement` described in its Markdown page; the first is
`CMHarrisBettiSmoothLevelStatement`.
