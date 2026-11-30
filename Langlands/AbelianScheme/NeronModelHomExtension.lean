import Langlands.AbelianScheme.NeronModel
import Langlands.AbelianScheme.RelativeHomNeronExtension
import Langlands.GroupScheme.RelativeIdentityComponentMap

/-! # Homomorphisms of abelian varieties extend to their Néron models -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
  CategoryTheory.Over.braidedCategory

namespace Langlands.AbelianScheme

section GenericFibre

variable {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  (K : Type u) [Field K] [Algebra V K] [IsFractionRing V K]

/-- Over a discrete valuation ring `V` with fraction field `K`, every homomorphism of the generic
fibres of group schemes `G` and `H` is the base change of a homomorphism `G ⟶ H`, if `G` is
smooth and `H` has the Néron mapping property. -/
theorem baseChange_map_surjective_of_neronModelPropertyBundle
    (G H : Grp (Over (Spec (CommRingCat.of V)))) [Smooth G.X.hom]
    (hH : NeronModelInfra.NeronModelPropertyBundle V K H.X.hom) :
    Function.Surjective
      ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap V K)))).map :
        (G ⟶ H) → _) := by
  intro ψ
  have : IsSeparated H.X.hom := hH.separated
  let v : NeronModelInfra.SchemeHomOver
      (pullback.snd G.X.hom (NeronModelInfra.specGenericFibreInclusion V K))
      (pullback.snd H.X.hom (NeronModelInfra.specGenericFibreInclusion V K)) :=
    ⟨ψ.hom.hom.left, Over.w ψ.hom.hom⟩
  obtain ⟨φ, hφ⟩ := (hH.neronMapping G.X.left G.X.hom inferInstance).2 v
  let φ' : G.X ⟶ H.X := Over.homMk φ.1 φ.2
  have hmap : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap V K)))).map φ' =
      ψ.hom.hom := by
    apply Over.OverMorphism.ext
    have h1 : (NeronModelInfra.genericFibreRestrict V K H.X.hom G.X.hom φ).1 = ψ.hom.hom.left :=
      congrArg Subtype.val hφ
    rw [← h1]
    apply pullback.hom_ext
    · simp [NeronModelInfra.genericFibreRestrict, φ']
    · simp [NeronModelInfra.genericFibreRestrict, φ']
  have : IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap V K)))).map φ') := by
    rw [hmap]; infer_instance
  have hflat₀ : Flat (𝟙_ (Over (Spec (CommRingCat.of V)))).hom := by
    rw [Over.tensorUnit_hom]; exact MorphismProperty.id_mem @Flat _
  have hflat₂ : Flat (G.X ⊗ G.X).hom := by
    rw [Over.tensorObj_hom]; infer_instance
  have : IsMonHom φ' :=
    isMonHom_of_map (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap V K)))) φ'
      (fun _ _ h => genericFibre_map_injective K h) (fun _ _ h => genericFibre_map_injective K h)
  refine ⟨Grp.homMk φ', ?_⟩
  apply Grp.hom_ext
  exact hmap

end GenericFibre

namespace NeronModel

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A A' : AbelianScheme (Spec (CommRingCat.of L))}

/-- **The Néron mapping property for homomorphisms.** A homomorphism `f : A ⟶ A'` of abelian
varieties over `L` extends to a homomorphism of their Néron models: there is a homomorphism
`F : N.group ⟶ N'.group` of commutative group schemes over `Spec W` whose generic fibre,
transported along the identifications `genericIso`, is `f`. -/
theorem exists_hom_extension (N : NeronModel W L A) (N' : NeronModel W L A') (f : A ⟶ A') :
    ∃ F : N.group ⟶ N'.group,
      AbelianScheme.commHom f ≫ N'.genericIso.hom =
        N.genericIso.hom ≫
          (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map F := by
  have : Smooth N.group.X.hom := N.property.smooth
  obtain ⟨F₀, hF₀⟩ := baseChange_map_surjective_of_neronModelPropertyBundle L N.group.toGrp
    N'.group.toGrp N'.property
    (CommGroupScheme.groupHom (N.genericIso.inv ≫ AbelianScheme.commHom f ≫ N'.genericIso.hom))
  refine ⟨Additive.ofMul F₀, ?_⟩
  have hmap : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map
      (Additive.ofMul F₀) = N.genericIso.inv ≫ AbelianScheme.commHom f ≫ N'.genericIso.hom :=
    congrArg Additive.ofMul hF₀
  rw [hmap, Iso.hom_inv_id_assoc]

/-- A homomorphism of Néron models restricts to relative identity components of the geometric
special fibres: for relative identity components `i : J ⟶ N.geometricSpecialFibre` and
`i' : J' ⟶ N'.geometricSpecialFibre` there is a homomorphism `φ : J ⟶ J'` compatible with the
geometric special fibre of `F`. -/
theorem exists_identityComponent_comp_eq {N : NeronModel W L A} {N' : NeronModel W L A'}
    (F : N.group ⟶ N'.group)
    {J J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (i' : J' ⟶ N'.geometricSpecialFibre)
    (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i')) :
    ∃ φ : J ⟶ J', φ ≫ i' = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map F := by
  obtain ⟨φ, hφ⟩ := hi.exists_comp_eq hi'
    (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (geometricSpecialPoint W)).map F))
  exact ⟨Additive.ofMul φ, congrArg Additive.ofMul hφ⟩

end NeronModel

/-- **Homomorphisms of abelian varieties extend to Néron models and their identity
components.** Let `W` be a discrete valuation ring with fraction field `L`, and let
`f : A ⟶ A'` be a homomorphism of abelian varieties over `L` with Néron models `N` and `N'`.
Then there is a homomorphism `F : N.group ⟶ N'.group` whose generic fibre, transported along
the identifications `genericIso`, is `f`; and for all relative identity components `J` of the
geometric special fibre of `N` and `J'` of that of `N'`, the geometric special fibre of `F`
restricts to a homomorphism `φ : J ⟶ J'`. -/
def NeronModelHomExtensionStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A A' : AbelianScheme (Spec (CommRingCat.of L))) (N : NeronModel W L A)
    (N' : NeronModel W L A') (f : A ⟶ A'),
    ∃ F : N.group ⟶ N'.group,
      AbelianScheme.commHom f ≫ N'.genericIso.hom =
        N.genericIso.hom ≫
          (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map F ∧
      ∀ (J J' : CommGroupScheme
          (Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField W)))))
        (i : J ⟶ N.geometricSpecialFibre),
        GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
          (CommGroupScheme.groupHom i) →
        ∀ (i' : J' ⟶ N'.geometricSpecialFibre),
          GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
            (CommGroupScheme.groupHom i') →
          ∃ φ : J ⟶ J', φ ≫ i' = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map F

/-- The proposition `NeronModelHomExtensionStatement` holds. -/
theorem neronModelHomExtension : NeronModelHomExtensionStatement.{u} := by
  intro W L _ _ _ _ _ _ A A' N N' f
  obtain ⟨F, hF⟩ := NeronModel.exists_hom_extension N N' f
  exact ⟨F, hF, fun J J' i hi i' hi' => NeronModel.exists_identityComponent_comp_eq F i hi i' hi'⟩

end Langlands.AbelianScheme
