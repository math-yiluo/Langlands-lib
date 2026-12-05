# Matsushima's formula at each small level of the Harris CM Shimura varieties

The module `Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement` defines the automorphic
side of Matsushima's formula at each small level as a presheaf on the small CM levels, and one
proposition, `CMHarrisBettiLevelMatsushimaStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states the proposition and does not prove
it.

## Variables

The data are those of `Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement`, in the
same order: a central simple unitary datum `D` of rank `r + 1` over the CM field `F` with
totally real subfield `E` and algebra `A` (finite-dimensional over `ℚ`), Harris's signature
charts `C` for the section `harrisCMSection E (algebraMap L F) τ₀`, a number field `K`, a
`K`-vector space `W` and an algebraic representation
`ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` of the similitude group `GG`
of `D.rationalInvolution`. The instance arguments `[IsCMField F]`, `[IsScalarTower E F A]`,
`[IsScalarTower ℚ F A]` and `[Module.Finite K W]` are binders of the proposition, as there.

## The automorphic side

Write `z = D.positiveRealScalarStabilizer C` for the positive real scalars `ℝ_{>0}` inside the
stabilizer `K∞ = D.archimedeanCentralizer C`, and fix an algebra structure of `ℂ` over `K`. For
a homomorphism `χ : positiveRealScalars →* ℂˣ`, the module
`Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter` defines the automorphic forms `𝒜_χ`
of `GG` on which `ℝ_{>0}` acts through `χ` (`automorphicCharacterForms`), with the actions of
`K∞`, of `𝔤_ℂ = D.complexLieAlgebra` and of `GG(𝔸_f)` by right translation, and the coefficient
vectors `W_{χ⁻¹} ⊆ ℂ ⊗_K W` on which `ℝ_{>0}` acts through `χ⁻¹`
(`coefficientCharacterVectors`), with the actions of `K∞` and `𝔤_ℂ`.

- `cmHarrisAutomorphicCharacterLevelCohomology D C ρ χ i` is the presheaf
  `levelTensorCohomologyPresheaf` of the module `Langlands.Shimura.LevelRelativeCohomologyPresheaf`
  for these data and the Harish-Chandra pair `D.archimedeanPair C`: on compact open levels `K_f`
  of `GG(𝔸_f)` it is `K_f ↦ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_f} ⊗ W_{χ⁻¹})`, and an arrow with element `g`
  acts by right translation by `g` on the forms. Its value at `K_f` is the module
  `automorphicCharacterLevelCohomology` of `SimilitudeAutomorphicCharacter` at the subgroup
  `K_f`.
- `cmHarrisAutomorphicLevelCohomology D C ρ i : (SmallCMLevel D)ᵒᵖ ⥤ ModuleCat ℂ` is the direct
  sum (`directSumPresheaf`) over all `χ` of these presheaves composed with the opposite of the
  level functor `cmHarrisInverseOppositeLevel D`. At a small level `U` it is
  `⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, where `K_U = inverseOpposite U` is the ordinary
  level of `U`; a transporter `b : V ⟶ U` acts by right translation by its ordinary element
  `g = (unop b.element)⁻¹`, which satisfies `g⁻¹ K_V g ⊆ K_U`.

## The statement

`CMHarrisBettiLevelMatsushimaStatement D C ρ` says: if `D` is a division algebra
(`D.IsDivision`), then for every algebra structure of `ℂ` over `K` and every degree `i` there
is an isomorphism of functors `(SmallCMLevel D)ᵒᵖ ⥤ ModuleCat ℂ`

  `cmHarrisBettiLevelCohomology D C ρ i ⋙ extensionUsingAlgebra _ ≅
    cmHarrisAutomorphicLevelCohomology D C ρ i`.

The left side is `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)`, the extension of scalars of the Betti
cohomology of the module `HarrisTaylorCMBettiLevelCohomology`, with the Betti pullbacks along
the transporters. Being an isomorphism of functors, it identifies the Betti pullback along every
transporter `b` with right translation of forms by the ordinary element of `b`.

## Source and derivation

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, 2nd ed., Corollary VII.2.7 (printed p. 142, with Proposition VII.2.5 on printed
p. 141), identify the cohomology `H^*(Γ; E)` of a discrete subgroup `Γ` of a Lie group `G`, for
a finite-dimensional representation `E` of `G`, with `H^*(𝔤, K; C^∞(Γ\G) ⊗ E)`; for torsion-free
`Γ` this is the cohomology of `Γ\G/K` with coefficients in the local system of `E`
(Theorem VII.2.2, by de Rham's theorem). For cocompact `Γ`, Theorem VII.5.2 (printed p. 148)
replaces `C^∞(Γ\G)` by the algebraic direct sum of the `K`-finite vectors of the irreducible
constituents of `L²(Γ\G)`. Harris and Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties* (2001), §III.2, printed p. 103, use the adelic form of this formula for the
direct limit over levels, as recalled in `HarrisCMBettiTowerMatsushimaStatement.md`.

The statement at a fixed level is derived from these as follows. The complex points at a small
level `U` are the double quotient `GG(ℚ) \ (X × GG(𝔸_f)/K_U)` (`cmHarrisComplexPointTower`,
through `C.tower`), and the Betti pullback along a transporter is pullback along right
translation by its ordinary element (`cmHarrisComplexTransportLift`). Applying Corollary VII.2.7
to each component, the de Rham complex of `W_ℂ` on this quotient is the relative complex of
`(𝔤_ℂ, K∞)` with coefficients in the smooth functions on `GG(ℚ) \ GG(𝔸)` fixed by `K_U` tensored
with `W_ℂ`, naturally for right translations. The positive real scalars lie in `K∞`, so the
cochains take values in the vectors fixed by `ℝ_{>0}`; as `ℝ_{>0}` acts on the
finite-dimensional algebraic representation `W_ℂ` through finitely many characters, these are
the direct sum over `χ` of the functions of central character `χ` tensored with `W_{χ⁻¹}`, and
only finitely many summands are nonzero. For a division algebra the quotient
`GG(ℚ) ℝ_{>0} \ GG(𝔸)` is compact, and Theorem VII.5.2 replaces the smooth functions of central
character `χ` by the automorphic forms `𝒜_χ`, which are `K∞`-finite and `Z(𝔤_ℂ)`-finite; this
replacement is compatible with taking `K_U`-fixed vectors and with right translation.

The statement combines two analytic inputs, the de Rham comparison for the local system and the
passage from smooth functions to automorphic forms. Taking the colimit over the levels recovers
`CMHarrisBettiTowerMatsushimaStatement`, whose right side is the relative cohomology of all of
`𝒜_χ`: every class there comes from a level, and the classes of a level inject, by averaging
over the compact open subgroup `K_U`.
