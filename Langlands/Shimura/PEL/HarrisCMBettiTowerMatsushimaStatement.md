# Matsushima's formula for the complexified Betti tower of the Harris CM Shimura varieties

The module `Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement` defines one
proposition, `CMHarrisBettiTowerMatsushimaStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states it and does not prove it.

## Variables

The data are those of `Langlands.Shimura.PEL.HarrisCMBettiTowerSemisimpleStatement`, in the
same order: a central simple unitary datum `D` of rank `r + 1` over the CM field `F` with
totally real subfield `E` and algebra `A` (finite-dimensional over `ℚ`), Harris's signature
charts `C` for the section `harrisCMSection E (algebraMap L F) τ₀`, a number field `K`, a
finite-dimensional `K`-vector space `W` and an algebraic representation
`ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` of the similitude group `GG`
of `D.rationalInvolution`. The instance arguments `[IsCMField F]`, `[IsScalarTower E F A]`,
`[IsScalarTower ℚ F A]` and `[Module.Finite K W]` are binders of the definition, as there.

## The statement

`CMHarrisBettiTowerMatsushimaStatement D C ρ` says: if `D` is a division algebra
(`D.IsDivision`), then for every algebra structure of `ℂ` over `K`, every finite type `I` and
every degree `i`, there is an equivalence of representations of
`GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints` (`Representation.Equiv`) between

- the complexified Betti tower
  `(towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i) _).V.representation`, the
  colimit over small levels `U` of `ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` with its action by
  pullback along right translation, as in the module `HarrisCMBettiTowerSemisimpleStatement`;
  and
- the direct sum `Representation.directSum`, over the pairs `(j, χ)` of an element `j ∈ I` and
  a homomorphism `χ : positiveRealScalars →* ℂˣ`, of the representations
  `D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ _ _ ρ i` of
  `Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology` on
  `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. Here `𝒜_χ` is the space of automorphic forms of `GG` on which
  the positive real scalars `ℝ_{>0} ⊆ K∞` (`D.positiveRealScalarStabilizer C`) act through `χ`,
  `W_{χ⁻¹}` is the subspace of `ℂ ⊗_K W` on which they act through `χ⁻¹`, and `GG(𝔸_f)` acts
  by right translation of the forms.

## Source

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
§III.2, printed p. 103, write Matsushima's formula for the direct limit over levels:
`lim_U H^i(X_{U,τ}(ℂ), L_{ι(ξ)}) ≅ ⊕_π π^∞ ⊗ H^i(Lie G_τ(ℝ), U_τ, π_∞ ⊗ ι(ξ))^{# ker¹(ℚ, G_τ)}`,
the sum over the irreducible constituents of the automorphic forms, as recalled in
`HarrisCMBettiTowerSemisimpleStatement.md`. Borel and Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed., §VII.2 (printed
pp. 139–141), express the cohomology of a compact locally symmetric space with coefficients in
the local system of a finite-dimensional representation `E` as relative Lie algebra cohomology
with coefficients in the smooth functions tensored with `E`, and Theorem VII.5.2 (printed
p. 148) reduces it to the `K`-finite vectors of the irreducible constituents of `L²`.

The statement is derived from these as follows. The complex points `C.tower` of the Harris CM
variety at level `U` are one double quotient `GG(ℚ) \ (X × GG(𝔸_f)/U)`, and the factor `I` of
the Betti level presheaf `cmHarrisBettiComponentLevelCohomology` is a finite product, so the
tower is a direct sum over `I` of copies of `colim_U H^i(Sh_U(ℂ), W_ℂ)`. The positive real
scalars lie in the stabilizer `K∞`, so relative cochains with coefficients in
`𝒜 ⊗ W_ℂ` take values in the vectors fixed by `ℝ_{>0}`. As `ℝ_{>0}` acts on the
finite-dimensional algebraic representation `W_ℂ` through finitely many characters, these are
the direct sum over `χ` of `𝒜_χ ⊗ W_{χ⁻¹}`, and only finitely many summands are nonzero. The
automorphic forms used here are `K∞`-finite and `Z(𝔤_ℂ)`-finite; for a division algebra the
quotient `GG(ℚ) ℝ_{>0} \ GG(𝔸)` is compact and Theorem VII.5.2 identifies the relative
cohomology of the smooth functions with that of these forms.
