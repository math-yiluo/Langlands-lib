import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityReduction

/-! # The determinant of a dynamic centralizer on `Lie U`, restricted to a split torus

For a cocharacter `χ` of `G` with represented centralizer `Z(χ)` and unipotent subgroup `U(χ)`,
the determinant `δ_U` of `Z(χ)` acting on `Lie U(χ)` restricts to a split torus `S ⟶ Z(χ)`
through which `χ` factors as the sum of the characters of `S` in `Lie G` that are positive on
the factoring cocharacter, each counted with the dimension of its weight space. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Dynamic

/-- **Restriction of `det(Ad | Lie U(χ))` to a split torus of the centralizer.** Let `χ` be a
cocharacter of an affine group scheme `G` locally of finite type over a field `k`, with
representatives `iZ : Z ⟶ G` of `Z(χ)` and `iU : U ⟶ G` of `U(χ)`. Let `S` be a split torus,
`s : S ⟶ Z` a homomorphism and `j` a cocharacter of `S` with `j ≫ s ≫ iZ = χ`. Then the
determinant of `Z` acting on `Lie U` by conjugation restricts along `s` to

`∑_{⟨α, j⟩ > 0} dim 𝔤_α · α`,

the sum over the characters `α` of `S` with positive pairing against `j`, with `𝔤_α` the
`α`-weight space of `S` acting on `Lie G` through `s ≫ iZ`. -/
theorem centralizerDeterminantCharacter_restrict {k : Type u} [Field k]
    {G Z U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom U.X.hom] [IsAffine Z.X.left]
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (centralizer χ).IsRepresentedBy iZ) (hU : (unipotent χ).IsRepresentedBy iU)
    {d : ℕ} (c : Lie.FiniteCoordinates U d)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsSplitTorus S.toGrp)
    (s : S.toGrp ⟶ Z) (j : cocharacterLattice S)
    (hj : CommGroupScheme.groupHom j ≫ s ≫ iZ = χ) :
    rationalCharacters.equivCharacterLattice S
        (characterRestrict s ((centralizerAdjointAction hZ hU).determinantCharacter c)) =
      ∑ᶠ (α : characterLattice S) (_ : 0 < latticePairing S α j),
        (Module.finrank k (weightSpace (s ≫ iZ) α) : ℤ) • α := by
  classical
  subst hj
  rw [characterRestrict_centralizerAdjointDeterminant hS (s ≫ iZ) j hZ hU s rfl c,
    positiveWeightCharacter, AddEquiv.map_finsum]
  apply finsum_congr
  intro α
  rw [finsum_eq_if, map_nsmul, AddEquiv.apply_symm_apply]
  by_cases hα : 0 < latticePairing S α j
  · simp only [hα, ↓reduceIte, natCast_zsmul]
  · simp only [hα, ↓reduceIte, zero_smul]

end Langlands.GroupScheme.Dynamic
