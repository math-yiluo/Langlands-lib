import Langlands.GroupScheme.RelativeIdentityComponent

/-! # Homomorphisms of group schemes preserve relative identity components -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- A homomorphism of group schemes over a field maps the connected component of the identity
point into the connected component of the identity point. -/
theorem IdentityComponent.image_identitySet_subset {k : Type u} [Field k]
    {G G' : GroupScheme (Spec (CommRingCat.of k))} (F : G ⟶ G') :
    F.hom.hom.left '' IdentityComponent.identitySet G ⊆ IdentityComponent.identitySet G' := by
  have hF : F.hom.hom.left (IdentityComponent.identityPoint G) =
      IdentityComponent.identityPoint G' := by
    simp only [IdentityComponent.identityPoint]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsMonHom.one_hom]
  refine (isConnected_connectedComponent.image _
    F.hom.hom.left.continuous.continuousOn).isPreconnected.subset_connectedComponent ?_
  exact ⟨_, mem_connectedComponent, hF⟩

/-- Postcomposition with a homomorphism of group schemes preserves the relative identity
component criterion `InRelativeIdentityComponent`. -/
theorem InRelativeIdentityComponent.comp {S : Scheme.{u}} {G G' : GroupScheme S}
    {T : Over S} {x : T ⟶ G.X} (hx : InRelativeIdentityComponent G x) (f : G ⟶ G') :
    InRelativeIdentityComponent G' (x ≫ f.hom.hom) := by
  intro s
  rintro _ ⟨y, rfl⟩
  have hcomp : RelativeIdentityComponent.residueFiberPoint G' (x ≫ f.hom.hom) s =
      RelativeIdentityComponent.residueFiberPoint G x s ≫
        ((GroupScheme.baseChange (S.fromSpecResidueField s)).map f).hom.hom :=
    (Over.pullback (S.fromSpecResidueField s)).map_comp x f.hom.hom
  rw [hcomp, Over.comp_left, Scheme.Hom.comp_apply]
  exact IdentityComponent.image_identitySet_subset
    ((GroupScheme.baseChange (S.fromSpecResidueField s)).map f) ⟨_, hx s ⟨y, rfl⟩, rfl⟩

/-- A homomorphism of group schemes `F : G ⟶ G'` restricts to the relative identity components:
for relative identity components `i : H ⟶ G` and `i' : H' ⟶ G'` there is a homomorphism
`φ : H ⟶ H'` with `φ ≫ i' = i ≫ F`. -/
theorem IsRelativeIdentityComponent.exists_comp_eq {S : Scheme.{u}}
    {G G' H H' : GroupScheme S} {i : H ⟶ G} {i' : H' ⟶ G'}
    (hi : IsRelativeIdentityComponent G i) (hi' : IsRelativeIdentityComponent G' i')
    (F : G ⟶ G') : ∃ φ : H ⟶ H', φ ≫ i' = i ≫ F := by
  have hx : InRelativeIdentityComponent G i.hom.hom :=
    (hi.factors_iff H.X i.hom.hom).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨y, hy⟩ := (hi'.factors_iff H.X (i.hom.hom ≫ F.hom.hom)).mpr (hx.comp F)
  have : IsOpenImmersion i'.hom.hom.left := hi'.isOpenImmersion
  have hrange : Set.range (i ≫ F).hom.hom.left ⊆ Set.range i'.hom.hom.left := by
    rintro _ ⟨z, rfl⟩
    refine ⟨y.left z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hy]
    rfl
  exact ⟨IdentityComponent.liftHom i' (i ≫ F) hrange, IdentityComponent.liftHom_fac _ _ _⟩

end Langlands.GroupScheme
