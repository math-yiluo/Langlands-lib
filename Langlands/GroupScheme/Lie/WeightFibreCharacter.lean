import Langlands.GroupScheme.Lie.LeviWeightFibreDeterminantProof

/-! # Weight-fibre determinant characters over the ground field

For a central split torus `A` of an affine group scheme `M` mapping to `G`, the determinant of
`M` on the `β`-weight space of `A` in `Lie G` is a rational character of `M` whose restriction to
any split torus `S` through which `A` factors is the sum of the characters of `S` lying over `β`,
each counted with the dimension of its weight space. This is the case without field extension of
`LeviWeightFibreDeterminantStatement`; it is proved here directly, with the same witness. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Only finitely many characters of a split torus acting on `Lie G` have a nonzero weight
space. -/
theorem finite_weightSpace_ne_bot {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G) :
    {α : characterLattice S | weightSpace i α ≠ ⊥}.Finite := by
  classical
  exact Submodule.finite_ne_bot_of_iSupIndep
    (isInternal_weightSpace_of_isSplitTorus k G S hS i).submodule_iSupIndep

section WeightFibre

variable {k : Type u} [Field k] {G M : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom M.X.hom]

/-- **The weight-fibre determinant character.** For a central homomorphism `a : A ⟶ M` from a
split torus and a character `β` of `A`, the determinant of `M`, acting through `l : M ⟶ G` and
the adjoint representation, on the `β`-weight space `𝔤_β` of `A` in `Lie G`. The weight space is
`M`-stable because `a` is central. -/
def weightFibreCharacter (l : M ⟶ G) {A : CommGroupScheme (Spec (CommRingCat.of k))}
    (a : A.toGrp ⟶ M) (hA : IsSplitTorus A.toGrp) (ha : IsCentral a) (β : characterLattice A) :
    rationalCharacters M :=
  haveI : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  Lie.stableDeterminantCharacter (isAdjointStable_weightSpace_of_isCentral G l a hA ha β)

/-- **Restriction of the weight-fibre character to a split torus.** For every split torus `S`,
every `s : S ⟶ M` and every `j : A ⟶ S` with `j ≫ s = a`, the restriction of
`weightFibreCharacter l a hA ha β` to `S` is the sum of the characters `α` of `S` with
`j ≫ α = β`, each counted with the dimension of its weight space in `Lie G`. -/
theorem weightFibreCharacter_restrict (l : M ⟶ G)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ M)
    (hA : IsSplitTorus A.toGrp) (ha : IsCentral a) (β : characterLattice A)
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ M) (j : A ⟶ S)
    (hS : IsSplitTorus S.toGrp) (hjs : CommGroupScheme.groupHom j ≫ s = a) :
    rationalCharacters.equivCharacterLattice S
        (characterRestrict s (weightFibreCharacter l a hA ha β)) =
      ∑ᶠ (α : characterLattice S) (_ : j ≫ α = β),
        (Module.finrank k (weightSpace (s ≫ l) α) : ℤ) • α := by
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have hV := isAdjointStable_weightSpace_of_isCentral G l a hA ha β
  have hVeq : weightSpace (a ≫ l) β = ⨆ α : {α : characterLattice S // j ≫ α = β},
      weightSpace (s ≫ l) α.val := by
    rw [← hjs, Category.assoc]
    exact weightSpace_comp_eq_iSup hS hA j (s ≫ l) β
  obtain ⟨J, _, _, e, w, he, hsum⟩ :=
    exists_weightBasis_of_eq_iSup hS (s ≫ l) (fun α => j ≫ α = β) _ hVeq
  have : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  have : IsAffine S.X.left := isAffine_of_isAffineHom S.toGrp.X.hom
  rw [weightFibreCharacter, Lie.characterRestrict_stableDeterminantCharacter hV s e w he, map_sum]
  simp only [AddEquiv.apply_symm_apply]
  exact hsum

/-- **Weight-fibre determinant characters.** Let `G` be an affine group scheme locally of finite
type over a field `k`, `l : M ⟶ G` a homomorphism from an affine group scheme `M`, and
`a : A ⟶ M` a central homomorphism from a split torus `A`. For each character `β` of `A` there is
a rational character `χ` of `M` such that, for every split torus `S`, every `s : S ⟶ M` and every
`j : A ⟶ S` with `j ≫ s = a`, the restriction of `χ` to `S` is the sum of the characters `α` of
`S` with `j ≫ α = β`, each counted with the dimension of its weight space in `Lie G`. -/
theorem exists_weightFibreCharacter (l : M ⟶ G)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ M)
    (hA : IsSplitTorus A.toGrp) (ha : IsCentral a) (β : characterLattice A) :
    ∃ χ : rationalCharacters M,
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ M) (j : A ⟶ S),
        IsSplitTorus S.toGrp → CommGroupScheme.groupHom j ≫ s = a →
        rationalCharacters.equivCharacterLattice S (characterRestrict s χ) =
          ∑ᶠ (α : characterLattice S) (_ : j ≫ α = β),
            (Module.finrank k (weightSpace (s ≫ l) α) : ℤ) • α :=
  ⟨weightFibreCharacter l a hA ha β, fun S s j hS hjs =>
    weightFibreCharacter_restrict l a hA ha β S s j hS hjs⟩

end WeightFibre

end Langlands.GroupScheme
