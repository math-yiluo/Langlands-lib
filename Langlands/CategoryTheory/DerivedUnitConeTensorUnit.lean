import Langlands.CategoryTheory.DerivedUnitConeTensor
import Langlands.CategoryTheory.DerivedConeTensorUnit
import WeilConjectures.CategoryTheory.Adjunction.ProjectionMorphismMonoidal
import WeilConjectures.CategoryTheory.Abelian.Flat.Basic

/-!
# The unit law for the tensor comparison of the cone of a whiskered unit

Let `j ⊣ r` be an adjunction of additive functors and `i` an additive functor between Grothendieck
abelian closed braided monoidal categories, with `j` strong monoidal on complexes and `i` lax
monoidal on complexes with invertible unit comparison. The tensor comparison
`unitConeTensorHom adj αi : T(X) ⊗ Li(Y) ⟶ T(X ⊗ Y)` of the derived cone triangles `T` of the
whiskered unit `i ⟶ i r j` (module `Langlands.CategoryTheory.DerivedUnitConeTensor`) satisfies
the unit law: its third component at `(X, 𝟙)`, followed by the map of cone triangles of the
right unitor of `X`, is `T(X)₃ ◁ υ` followed by the right unitor, for the map `υ : Li(𝟙) ⟶ 𝟙`
given by the identification `αi` of `Li` with `i` at the unit complex and the inverse of the unit
comparison of `i` on complexes (`unitConeTensorHom_unit_hom₃_of_eq`).

The chain-level ingredients are the unit laws of the tensorators of `i` and `j` on complexes and
of the projection morphism of `j ⊣ r` (`unitChainB_comp_map_rightUnitor`), and the K-flatness of
the unit complex (`kFlat_tensorUnit`).
-/

noncomputable section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

section Unitality

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [MonoidalCategory 𝒞] [MonoidalCategory 𝒟]

/-- For a lax monoidal functor with invertible unit comparison `ε`, the tensorator at `(K, 𝟙)`
followed by the image of the right unitor is `F K ◁ ε⁻¹` followed by the right unitor. -/
theorem μ_comp_map_rightUnitor_hom (F : 𝒞 ⥤ 𝒟) [F.LaxMonoidal]
    [IsIso (Functor.LaxMonoidal.ε F)] (K : 𝒞) :
    Functor.LaxMonoidal.μ F K (𝟙_ 𝒞) ≫ F.map (ρ_ K).hom =
      (F.obj K ◁ inv (Functor.LaxMonoidal.ε F)) ≫ (ρ_ (F.obj K)).hom := by
  rw [Functor.LaxMonoidal.right_unitality, ← whiskerLeft_comp_assoc, IsIso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]

omit [MonoidalCategory 𝒞] [MonoidalCategory 𝒟] in
/-- A pasting of `x ≫ y = ρ'` and `μ ≫ ρ' = k`. -/
theorem comp_comp_eq_of_comp_eq {A B C' D' : 𝒟} {μ : A ⟶ B} {x : B ⟶ C'} {y : C' ⟶ D'}
    {ρ' : B ⟶ D'} {k : A ⟶ D'} (h : x ≫ y = ρ') (h' : μ ≫ ρ' = k) : (μ ≫ x) ≫ y = k := by
  rw [Category.assoc, h, h']

omit [MonoidalCategory 𝒞] [MonoidalCategory 𝒟] in
/-- If `a` and `b` are identities and `x ≫ y = υ`, then `L(a) ≫ x ≫ y = υ ≫ b`. -/
theorem map_comp_comp_eq_comp_of_eq_id (L : 𝒞 ⥤ 𝒟) {A : 𝒞} {Z W : 𝒟} (a : A ⟶ A)
    (ha : a = 𝟙 A) (x : L.obj A ⟶ Z) (y : Z ⟶ W) (b : W ⟶ W) (hb : b = 𝟙 W)
    (υ : L.obj A ⟶ W) (h : x ≫ y = υ) : L.map a ≫ x ≫ y = υ ≫ b := by
  subst ha hb
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, h]

omit [MonoidalCategory 𝒞] [MonoidalCategory 𝒟] in
/-- The morphism of a composite `α ≪≫ F(e ≪≫ G(s ≪≫ v))` of isomorphisms in which `e` has the
identity as morphism. -/
theorem trans_mapIso_trans_hom_of_hom_eq_id {ℰ : Type*} [Category* ℰ] (F : 𝒟 ⥤ 𝒞) (G : ℰ ⥤ 𝒟)
    {P : 𝒞} {S T U : ℰ} (α : P ≅ F.obj (G.obj S)) (e : G.obj S ≅ G.obj S) (he : e.hom = 𝟙 _)
    (s : S ≅ T) (v : T ≅ U) :
    (α ≪≫ F.mapIso (e ≪≫ G.mapIso (s ≪≫ v))).hom =
      α.hom ≫ F.map (G.map s.hom) ≫ F.map (G.map v.hom) := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, he, Category.id_comp, Functor.mapIso_hom,
    Iso.trans_hom, Functor.map_comp, Functor.map_comp]

end Unitality

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{v} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalClosed 𝒜] [BraidedCategory 𝒜]
  {𝒢 : Type u'} [Category.{v'} 𝒢] [Abelian 𝒢] [IsGrothendieckAbelian.{v'} 𝒢]
  [MonoidalCategory 𝒢] [MonoidalPreadditive 𝒢] [MonoidalClosed 𝒢] [BraidedCategory 𝒢]
  {𝒮 : Type u''} [Category.{v''} 𝒮] [Abelian 𝒮] [IsGrothendieckAbelian.{v''} 𝒮]
  [MonoidalCategory 𝒮] [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]

local instance hasColimitsOfSize_unitConeTensorUnit_𝒜 : HasColimitsOfSize.{0, 0} 𝒜 :=
  hasColimitsOfSizeShrink 𝒜

local instance hasColimitsOfSize_unitConeTensorUnit_𝒢 : HasColimitsOfSize.{0, 0} 𝒢 :=
  hasColimitsOfSizeShrink 𝒢

local instance hasColimitsOfSize_unitConeTensorUnit_𝒮 : HasColimitsOfSize.{0, 0} 𝒮 :=
  hasColimitsOfSizeShrink 𝒮

variable {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r)
  [(i.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal]
  [IsIso (Functor.LaxMonoidal.ε (i.mapHomologicalComplex (ComplexShape.up ℤ)))]

/-- The unit law of the chain-level comparison `unitChainB` at `(K, 𝟙)`: followed by the image
of the right unitor of `K`, it is `ε⁻¹` of `i` on complexes followed by the right unitor. -/
theorem unitChainB_comp_map_rightUnitor (K : CochainComplex 𝒜 ℤ) :
    unitChainB adj K (𝟙_ _) ≫
        (((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).map (ρ_ K).hom =
      ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ◁
          inv (Functor.LaxMonoidal.ε (i.mapHomologicalComplex (ComplexShape.up ℤ)))) ≫
        (ρ_ _).hom := by
  have h₁ := μ_comp_map_rightUnitor_hom (j.mapHomologicalComplex (ComplexShape.up ℤ)) K
  have h₂ := (adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism_unit
    ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have h₃ := μ_comp_map_rightUnitor_hom (i.mapHomologicalComplex (ComplexShape.up ℤ))
    ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
  have h₄ : (adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (𝟙_ _) ≫
        (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) K (𝟙_ _)) ≫
        (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map (ρ_ K).hom) =
      (ρ_ _).hom := by
    rw [← Functor.map_comp, h₁, h₂, Category.assoc, ← Functor.map_comp, Category.assoc,
      ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have h₅ : (i.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (𝟙_ _) ≫
          (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) K (𝟙_ _))) ≫
        (i.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map (ρ_ K).hom)) =
      (i.mapHomologicalComplex (ComplexShape.up ℤ)).map (ρ_ _).hom := by
    rw [← Functor.map_comp, Category.assoc, h₄]
  rw [unitChainB]
  exact comp_comp_eq_of_comp_eq h₅ h₃

/-- The unit complex of a Grothendieck abelian closed braided monoidal category is K-flat: it is
the unit in degree `0`, and the unit is flat (`ObjectProperty.flat_of_tensorIso` for the left
unitor of `𝟙`). -/
theorem kFlat_tensorUnit :
    (HomologicalComplex.quasiIso 𝒜 (.up ℤ)).kFlat (𝟙_ (CochainComplex 𝒜 ℤ)) :=
  (CochainComplex.kFlat_single_obj_iff_flat _ 0).2 (ObjectProperty.flat_of_tensorIso (λ_ (𝟙_ 𝒜)))

section Derived

variable [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w''} 𝒮]
  [Abelian.HasFunctorialFlatResolution 𝒜] [Abelian.HasFunctorialFlatResolution 𝒮]
  {Li : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (αi : DerivedCategory.Qh ⋙ Li ≅
    i.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

/-- **The unit law for `unitConeTensorHom`.** Suppose that the unit complex is K-flat and that
`υ : Li(𝟙) ⟶ 𝟙` is compatible with the unit comparisons of `Q` and the inverse of the unit
comparison of `i` on complexes through the identification of `Li` with `i` on K-flat complexes.
Then the third component of `unitConeTensorHom` at `(X, 𝟙)` followed by the map of derived cone
triangles of the right unitor of `X` is `T(X)₃ ◁ υ` followed by the right unitor. -/
theorem unitConeTensorHom_unit_hom₃
    (hP : (HomologicalComplex.quasiIso 𝒜 (.up ℤ)).kFlat (𝟙_ (CochainComplex 𝒜 ℤ)))
    (υ : Li.obj (𝟙_ _) ⟶ 𝟙_ _)
    (hυ : Li.map (Functor.LaxMonoidal.ε Q) ≫
        eApp Li (Functor.isoWhiskerLeft (CochainComplex.ιKFlat 𝒜)
          (DerivedCone.objQNatIso i Li αi)) ⟨𝟙_ _, hP⟩ ≫
          Q.map (inv (Functor.LaxMonoidal.ε (i.mapHomologicalComplex (ComplexShape.up ℤ)))) =
      υ ≫ Functor.LaxMonoidal.ε Q)
    (X : DerivedCategory 𝒜) :
    (((unitConeTensorHom adj αi).app X).app (𝟙_ _)).hom₃ ≫
        ((DerivedCone.derivedConeTriangle (DerivedCone.whiskeredUnit i adj)).map
          (ρ_ X).hom).hom₃ =
      (((DerivedCone.derivedConeTriangle (DerivedCone.whiskeredUnit i adj)).obj X).obj₃ ◁ υ) ≫
        (ρ_ _).hom :=
  derivedConeTensorHom_unit_hom₃ (unitChainTensorData adj) Li _ _
    (fun K => μ_comp_map_rightUnitor_hom _ K) (fun K => unitChainB_comp_map_rightUnitor adj K)
    hP υ hυ X

/-- The unit comparison of `Q` on complexes is the identity. -/
theorem ε_Q_eq_id : Functor.LaxMonoidal.ε (DerivedCategory.Q (C := 𝒜)) = 𝟙 _ := by
  change (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := 𝒜)) ≫
    DerivedCategory.Qh.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rfl

/-- **The unit law for `unitConeTensorHom`, for the counit.** If `υ : Li(𝟙) ⟶ 𝟙` is the
component of `αi` at the unit followed by the inverse of the unit comparison of `i` on complexes,
then the third component of `unitConeTensorHom` at `(X, 𝟙)` followed by the map of derived cone
triangles of the right unitor of `X` is `T(X)₃ ◁ υ` followed by the right unitor. -/
theorem unitConeTensorHom_unit_hom₃_of_eq (υ : Li.obj (𝟙_ _) ⟶ 𝟙_ _)
    (hυ : υ = αi.hom.app ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj (𝟙_ _)) ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient 𝒮 (ComplexShape.up ℤ)).map
        (inv (Functor.LaxMonoidal.ε (i.mapHomologicalComplex (ComplexShape.up ℤ))))))
    (X : DerivedCategory 𝒜) :
    (((unitConeTensorHom adj αi).app X).app (𝟙_ _)).hom₃ ≫
        ((DerivedCone.derivedConeTriangle (DerivedCone.whiskeredUnit i adj)).map
          (ρ_ X).hom).hom₃ =
      (((DerivedCone.derivedConeTriangle (DerivedCone.whiskeredUnit i adj)).obj X).obj₃ ◁ υ) ≫
        (ρ_ _).hom := by
  refine unitConeTensorHom_unit_hom₃ adj αi kFlat_tensorUnit υ
    (map_comp_comp_eq_comp_of_eq_id Li _ ε_Q_eq_id _ _ _ ε_Q_eq_id υ ?_) X
  subst hυ
  change (Li.map (𝟙 _) ≫ αi.hom.app _ ≫ 𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

end Derived

end Langlands.DerivedTensorCone
