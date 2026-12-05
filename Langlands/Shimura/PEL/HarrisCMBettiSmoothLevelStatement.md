# The de Rham comparison at each small level of the Harris CM Shimura varieties

The module `Langlands.Shimura.PEL.HarrisCMBettiSmoothLevelStatement` defines the relative Lie
algebra cohomology of the smooth `GG(ℚ)`-invariant functions at each compact open level as a
presheaf, and one proposition, `CMHarrisBettiSmoothLevelStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states the proposition and does not prove
it.

## Variables

The data are those of `Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement`, in the
same order: a central simple unitary datum `D` of rank `r + 1` over the CM field `F` with
totally real subfield `E` and algebra `A` (finite-dimensional over `ℚ`), Harris's signature
charts `C` for the section `harrisCMSection E (algebraMap L F) τ₀`, a number field `K`, a
`K`-vector space `W` and an algebraic representation
`ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` of the similitude group `GG`
of `D.rationalInvolution`. The instance arguments `[IsCMField F]`, `[IsScalarTower E F A]`,
`[IsScalarTower ℚ F A]` and `[Module.Finite K W]` are binders of the proposition, as there.

## The smooth side

Fix an algebra structure of `ℂ` over `K`, and write `K∞ = D.archimedeanCentralizer C`,
`𝔤_ℂ = D.complexLieAlgebra` and `W_ℂ = ℂ ⊗_K W`, with the actions
`D.coefficientKRepresentation C ρ` of `K∞` and `D.coefficientLie ρ` of `𝔤_ℂ`. The module
`Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions` defines the space
`C^∞(GG(ℚ) \ GG(𝔸)) = D.rationalSmoothFunctions` of complex functions on `GG(ℝ) × GG(𝔸_f)` that
are smooth in the archimedean variable and left invariant under `GG(ℚ)`, with the actions
`rationalKAction`, `rationalLie` and `rationalFiniteAction` of `K∞`, `𝔤_ℂ` and `GG(𝔸_f)`.

`cmHarrisSmoothLevelCohomology D C ρ i` is the presheaf `levelTensorCohomologyPresheaf` of the
module `Langlands.Shimura.LevelRelativeCohomologyPresheaf` for these data and the Harish-Chandra
pair `D.archimedeanPair C`: on compact open levels `K_f` of `GG(𝔸_f)` it is
`K_f ↦ H^i(𝔤_ℂ, K∞; C^∞(GG(ℚ) \ GG(𝔸))^{K_f} ⊗ W_ℂ)`, and an arrow with element `g` acts by
right translation by `g` on functions.

## The statement

`CMHarrisBettiSmoothLevelStatement D C ρ` says: if `D` is a division algebra (`D.IsDivision`),
then for every algebra structure of `ℂ` over `K` and every degree `i` there is an isomorphism of
functors `(SmallCMLevel D)ᵒᵖ ⥤ ModuleCat ℂ`

  `cmHarrisBettiLevelCohomology D C ρ i ⋙ extensionUsingAlgebra _ ≅
    (cmHarrisInverseOppositeLevel D).op ⋙ cmHarrisSmoothLevelCohomology D C ρ i`.

The left side is `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)`, the extension of scalars of the Betti cohomology
of the module `HarrisTaylorCMBettiLevelCohomology`, with the Betti pullbacks along the
transporters. On the right, `K_U = inverseOpposite U` is the ordinary level of a small level
`U`, and a transporter `b : V ⟶ U` acts by right translation by its ordinary element. Being an
isomorphism of functors, it identifies the Betti pullback along every transporter with that
right translation.

## Source and derivation

The statement is derived; no source states it in this form. Its ingredients are in Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
2nd ed., §VII.2, for a Lie group `G`, a closed subgroup `K`, `X = G/K`, a discrete subgroup `Γ`
and a finite-dimensional representation `(ρ, E)` of `G`:

- de Rham's theorem with coefficients in a locally constant sheaf, as in the proof of
  Theorem VII.2.2 (printed pp. 139–140): if `Γ` acts on `X` properly with finite isotropy
  groups, the `Γ`-invariant `E`-valued forms on `X` are a fine resolution of the sheaf of
  `Γ`-equivariant locally constant `E`-valued functions on `Γ\X`, by the Poincaré lemma and
  averaging over the isotropy groups. This is local on `X` and uses neither the connectedness nor
  the contractibility of `X`;
- Proposition VII.2.5 and Corollary VII.2.7 (printed pp. 141–142): pullback along
  `π : G → X` identifies the `Γ`-invariant `E`-valued forms on `X` with the horizontal, right
  `K`-equivariant `Γ`-invariant forms on `G`, that is, with relative cochains of `(𝔤, K)` with
  values in the smooth functions `f : G → E` with `f(γ g) = ρ(γ) f(g)`; the twist
  `f ↦ (g ↦ ρ(g)⁻¹ f(g))` identifies these functions with `C^∞(Γ\G) ⊗ E`, where `𝔤` and `K` act
  on `C^∞(Γ\G)` by right translation and on the tensor product diagonally. The first step uses
  only that `π` is the quotient by right translations of `K`, and the twist depends only on the
  point of `G`.

Borel and Wallach take `K` maximal compact, so that `X` is contractible (§VII.2, printed
p. 139). They use this to identify these complexes with the group cohomology `H^*(Γ; E)`, a step
that the derivation below does not use. Here `K` is `K∞`, which contains the positive real
scalars and is not compact, and `X = GG(ℝ)/K∞` need not be connected: in the rank-two case over
`E = ℚ` an element of multiplier `-1` exchanges two components.

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
§III.1, printed p. 92, describe the complex points of their Shimura variety at a level `U` as a
disjoint union of `#ker¹(ℚ, G)` copies of the double quotient `GG(ℚ) \ (X × GG(𝔸_f)/U)`, with
`GG(𝔸_f)` acting by right translation. The Library's `Sh_U(ℂ) = cmHarrisComplexPoints D C U` is
one copy, and the statement concerns one copy. Their Matsushima formula in §III.2, printed
p. 103, is the automorphic description of the direct limit over levels of the cohomology of the
full Shimura varieties, with the factor `#ker¹(ℚ, G)`; it motivates the statement, and the
derivation does not use it.

The derivation at a small level `U` with ordinary level `K_U` has four steps.

1. `Sh_U(ℂ)` is the quotient of `X × GG(𝔸_f)/K_U` by `GG(ℚ)`, and the Betti sheaf
   `𝒲 = cmHarrisLocalSystem D C ρ U` is the sheaf of `GG(ℚ)`-equivariant locally constant
   `W`-valued functions. At a small level the arithmetic groups of the components act freely
   and with compact quotients on the domain (in the division case, `cmHarrisCompactComponents`
   and `isQuotientCoveringMap_cmHarrisComponent` of the Library), so `𝒲` is the local system of
   `W`. At levels that are not small the stalk at a point is only the subspace of `W` fixed by
   its stabilizer, and the statement does not concern them.
   The coefficient inclusion `𝒲 → ℂ ⊗_K 𝒲` induces a map
   `ℂ ⊗_K H^i(Sh_U(ℂ), 𝒲) → H^i(Sh_U(ℂ), ℂ ⊗_K 𝒲)`, natural in the level. It is bijective
   because `Sh_U(ℂ)` is compact (`compactSpace_cmHarrisComplexPoints`, in the division case) and
   covered by finitely many component charts, so that its cohomology commutes with the direct
   sum `ℂ ≅ ⊕ K` of copies of `K`. By de Rham's theorem as above, applied to the complex
   coefficients `ℂ ⊗_K 𝒲`, the target is the cohomology of the complex of `GG(ℚ)`-invariant
   `W_ℂ`-valued smooth forms on `X × GG(𝔸_f)/K_U`, that is, of families of forms on `X` indexed
   by the discrete set `GG(𝔸_f)/K_U`. The Library proves the resulting comparison at each level,
   without naturality, as `cmHarrisComplexBettiDeRhamEquiv` of the module
   `HarrisTaylorCMDeRhamBetti`, when every real multiplier is positive and `A` is a division
   algebra.
2. Pullback along `GG(ℝ) × GG(𝔸_f)/K_U → X × GG(𝔸_f)/K_U`, the quotient by right translations
   of `K∞` on the first factor, identifies these forms with relative cochains of `(𝔤_ℂ, K∞)`
   with values in the functions `f` on `GG(ℝ) × GG(𝔸_f)/K_U`, smooth in the first variable, with
   `f(γ x, γ y) = ρ(γ) f(x, y)` for `γ ∈ GG(ℚ)`. This is the argument of Proposition VII.2.5 for
   the closed subgroup `K∞`.
3. The twist `F(x, y) = ρ(x)⁻¹ f(x, y)` of Corollary VII.2.7 makes `F` invariant under `GG(ℚ)`.
   Since `W_ℂ` is finite-dimensional, it identifies these functions with
   `C^∞(GG(ℚ) \ GG(𝔸))^{K_U} ⊗ W_ℂ`, with `𝔤_ℂ` and `K∞` acting diagonally, which are the
   actions defining `cmHarrisSmoothLevelCohomology D C ρ i` at `K_U`.
4. The Betti pullback along a transporter is induced by right translation on `GG(𝔸_f)` by its
   ordinary element (`cmHarrisComplexTransportLift`). Each identification commutes with this
   translation: de Rham's isomorphism is compatible with pullback along maps of quotients covered
   by equivariant maps, the projection in step 2 is the identity on the finite-adelic factor, and
   the twist in step 3 depends only on the archimedean variable. So the isomorphisms at all small
   levels form an isomorphism of functors.

The statement carries the division hypothesis of `CMHarrisBettiLevelMatsushimaStatement`; step 1
uses it through the compactness of `Sh_U(ℂ)`. This is the first of the two analytic inputs of
`CMHarrisBettiLevelMatsushimaStatement` described in its Markdown page; the second, the passage
to automorphic forms, is `CMHarrisAutomorphicSmoothLevelStatement`.
