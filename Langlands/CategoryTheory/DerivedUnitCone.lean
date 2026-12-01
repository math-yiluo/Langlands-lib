import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedFunctorOnComplexes

/-!
# The functorial cone of a derived unit followed by an exact functor

For an adjunction `j ⊣ r` of additive functors, `j` preserving K-injective complexes, a further
functor `i`, and functors `Li`, `Lj` on derived categories computed levelwise with an adjunction
`Lj ⊣ R(r)` compatible with `j ⊣ r`, the natural transformation `Li ⟶ Lj ⋙ R(r) ⋙ Li` given by
the derived unit (`derivedSpecialization`) has a functorial cone (`unitFunctorialCone`): the third
vertex of the derived cone triangle of the unit of `j ⊣ r` followed by `i`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

variable {𝒜 𝒢 𝒮 : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒮] [Abelian 𝒜] [Abelian 𝒢]
  [Abelian 𝒮] {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r)

variable (i) in
/-- The unit of `adj : j ⊣ r` followed by `i`, as a natural transformation `i ⟶ (j ⋙ r) ⋙ i`. -/
def whiskeredUnit : i ⟶ (j ⋙ r) ⋙ i where
  app A := i.map (adj.unit.app A)
  naturality _ _ f :=
    (i.map_comp _ _).symm.trans ((congrArg i.map (adj.unit.naturality f)).trans (i.map_comp _ _))

variable [HasDerivedCategory 𝒜] [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒮]
  [HasKInjectiveResolutions 𝒢]
  {Li : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (αi : DerivedCategory.Qh ⋙ Li ≅
    i.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lj : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒢}
  (αj : DerivedCategory.Qh ⋙ Lj ≅
    j.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : Lj ⊣ r.rightDerivedFunctor)

variable (Li) in
/-- The unit of `adj' : Lj ⊣ R(r)` followed by `Li`, as a natural transformation
`Li ⟶ Lj ⋙ R(r) ⋙ Li`. -/
def derivedSpecialization : Li ⟶ Lj ⋙ r.rightDerivedFunctor ⋙ Li where
  app K := Li.map (adj'.unit.app K)
  naturality _ _ f :=
    (Li.map_comp _ _).symm.trans
      ((congrArg Li.map (adj'.unit.naturality f)).trans (Li.map_comp _ _))

variable [j.PreservesKInjectiveComplexes]

/-- For a K-injective complex `I`, the isomorphism `R(r) (Lj (Q I)) ≅ Q (r (j I))`. -/
def pushPullKInjectiveIso (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    r.rightDerivedFunctor.obj (Lj.obj (DerivedCategory.Q.obj I)) ≅
      DerivedCategory.Q.obj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
  r.rightDerivedFunctor.mapIso (objQIso j Lj αj I) ≪≫
    r.rightDerivedFunctorObjQIso ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

theorem pushPullKInjectiveIso_hom_naturality {I J : CochainComplex 𝒜 ℤ} [I.IsKInjective]
    [J.IsKInjective] (f : I ⟶ J) :
    r.rightDerivedFunctor.map (Lj.map (DerivedCategory.Q.map f)) ≫
        (pushPullKInjectiveIso αj J).hom =
      (pushPullKInjectiveIso αj I).hom ≫
        DerivedCategory.Q.map ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :=
  paste₂
    ((r.rightDerivedFunctor.map_comp _ _).symm.trans
      ((congrArg r.rightDerivedFunctor.map (objQIso_hom_naturality j Lj αj f)).trans
        (r.rightDerivedFunctor.map_comp _ _)))
    (rightDerivedFunctorObjQIso_hom_naturality r
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map f))

/-- For a K-injective complex `I`, the isomorphism `Li (R(r) (Lj (Q I))) ≅ Q (i (r (j I)))`. -/
def nearbyKInjectiveIso (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    Li.obj (r.rightDerivedFunctor.obj (Lj.obj (DerivedCategory.Q.obj I))) ≅
      DerivedCategory.Q.obj ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) :=
  Li.mapIso (pushPullKInjectiveIso αj I) ≪≫
    objQIso i Li αi ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))

theorem nearbyKInjectiveIso_hom_naturality {I J : CochainComplex 𝒜 ℤ} [I.IsKInjective]
    [J.IsKInjective] (f : I ⟶ J) :
    Li.map (r.rightDerivedFunctor.map (Lj.map (DerivedCategory.Q.map f))) ≫
        (nearbyKInjectiveIso αi αj J).hom =
      (nearbyKInjectiveIso αi αj I).hom ≫
        DerivedCategory.Q.map ((i.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map f))) :=
  paste₂
    ((Li.map_comp _ _).symm.trans
      ((congrArg Li.map (pushPullKInjectiveIso_hom_naturality αj f)).trans (Li.map_comp _ _)))
    (objQIso_hom_naturality i Li αi _)

/-- The functor `Lj ⋙ R(r) ⋙ Li` on the K-injective complexes. -/
def nearbyKInjectivesIso :
    (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ Lj ⋙ r.rightDerivedFunctor ⋙ Li ≅
      CochainComplex.KInjectives.ι ⋙
        ((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (F := (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ Lj ⋙ r.rightDerivedFunctor ⋙ Li)
    (G := CochainComplex.KInjectives.ι ⋙
      ((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (fun I => haveI : I.obj.IsKInjective := I.property; nearbyKInjectiveIso αi αj I.obj)
    (fun {I J} f => by
      have : I.obj.IsKInjective := I.property
      have : J.obj.IsKInjective := J.property
      exact nearbyKInjectiveIso_hom_naturality αi αj f.hom)

/-- The functor `Li` lifts its values on the K-injective complexes. -/
@[reducible]
def liftingExact : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso 𝒜)
    (CochainComplex.KInjectives.ι ⋙ i.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) Li :=
  ⟨Functor.isoWhiskerLeft CochainComplex.KInjectives.ι (objQNatIso i Li αi)⟩

/-- The functor `Lj ⋙ R(r) ⋙ Li` lifts its values on the K-injective complexes. -/
@[reducible]
def liftingNearby : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso 𝒜)
    (CochainComplex.KInjectives.ι ⋙
      ((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (Lj ⋙ r.rightDerivedFunctor ⋙ Li) :=
  ⟨nearbyKInjectivesIso αi αj⟩

variable [HasKInjectiveResolutions 𝒜]

/-- The first vertex of the derived cone triangle of the unit is `Li`. -/
def unitConeπ₁Iso : derivedConeTriangle (whiskeredUnit i adj) ⋙ Triangle.π₁ ≅ Li :=
  letI := liftingExact αi
  Localization.liftNatIso (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso 𝒜)
    (kInjectiveConeTriangle (whiskeredUnit i adj) ⋙ Triangle.π₁)
    (CochainComplex.KInjectives.ι ⋙ i.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) _ _ (kInjectiveConeTriangleπ₁Iso (whiskeredUnit i adj))

/-- The second vertex of the derived cone triangle of the unit is `Lj ⋙ R(r) ⋙ Li`. -/
def unitConeπ₂Iso :
    derivedConeTriangle (whiskeredUnit i adj) ⋙ Triangle.π₂ ≅ Lj ⋙ r.rightDerivedFunctor ⋙ Li :=
  letI := liftingNearby (r := r) αi αj
  Localization.liftNatIso (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso 𝒜)
    (kInjectiveConeTriangle (whiskeredUnit i adj) ⋙ Triangle.π₂)
    (CochainComplex.KInjectives.ι ⋙
      ((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) _ _
    (kInjectiveConeTriangleπ₂Iso (whiskeredUnit i adj))

omit [HasDerivedCategory 𝒢] [HasKInjectiveResolutions 𝒢] [j.PreservesKInjectiveComplexes] in
theorem unitConeπ₁Iso_hom_app (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    (unitConeπ₁Iso adj αi).hom.app (DerivedCategory.Q.obj I) =
      ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
          (CochainComplex.KInjectives.mk I)).hom₁ ≫ (objQIso i Li αi I).inv := by
  let l := liftingExact αi
  refine (Localization.liftNatTrans_app (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso 𝒜) _ _ _ _ _ (CochainComplex.KInjectives.mk I)).trans ?_
  change ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
    (CochainComplex.KInjectives.mk I)).hom₁ ≫ 𝟙 _ ≫ (objQIso i Li αi I).inv = _
  exact congrArg (_ ≫ ·) (Category.id_comp _)

theorem unitConeπ₂Iso_hom_app (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    (unitConeπ₂Iso adj αi αj).hom.app (DerivedCategory.Q.obj I) =
      ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
          (CochainComplex.KInjectives.mk I)).hom₂ ≫ (nearbyKInjectiveIso αi αj I).inv := by
  let l := liftingNearby (r := r) αi αj
  refine (Localization.liftNatTrans_app (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso 𝒜) _ _ _ _ _ (CochainComplex.KInjectives.mk I)).trans ?_
  change ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
    (CochainComplex.KInjectives.mk I)).hom₂ ≫ 𝟙 _ ≫ (nearbyKInjectiveIso αi αj I).inv = _
  exact congrArg (_ ≫ ·) (Category.id_comp _)

private lemma spec_aux {𝒞 : Type*} [Category* 𝒞] {A B E E' N : 𝒞} {s : A ⟶ B} {p : B ⟶ E}
    {l' : E ⟶ N} {l : A ⟶ E'} {t : E' ⟶ N} {m : A ⟶ E} (h₁ : s ≫ p = m)
    (h₂ : m ≫ l' = l ≫ t) : s ≫ p ≫ l' = l ≫ t := by
  rw [reassoc_of% h₁, h₂]

variable (hη : ∀ X : HomotopyCategory 𝒜 (ComplexShape.up ℤ),
  adj'.unit.app (DerivedCategory.Qh.obj X) ≫ r.rightDerivedFunctor.map (αj.hom.app X) =
    DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app X) ≫
      r.rightDerivedFunctorUnit.app ((j.mapHomotopyCategory (ComplexShape.up ℤ)).obj X))

omit [HasKInjectiveResolutions 𝒜] in
include hη in
/-- On a K-injective complex `I`, the derived specialization is the image of the morphism of
complexes `i I ⟶ i (r (j I))` given by the unit of `adj`. -/
theorem derivedSpecialization_app_Q (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    (derivedSpecialization Li adj').app (DerivedCategory.Q.obj I) ≫
        (nearbyKInjectiveIso αi αj I).hom =
      (objQIso i Li αi I).hom ≫ DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex (whiskeredUnit i adj) (ComplexShape.up ℤ)).app I) := by
  have hu : adj'.unit.app (DerivedCategory.Q.obj I) ≫ (pushPullKInjectiveIso αj I).hom =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app I) := by
    have h := unit_app_Q adj αj adj' hη I
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))))
  have h₁ : Li.map (adj'.unit.app (DerivedCategory.Q.obj I)) ≫
        Li.map (pushPullKInjectiveIso αj I).hom =
      Li.map (DerivedCategory.Q.map
        ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app I)) :=
    (Li.map_comp _ _).symm.trans (congrArg Li.map hu)
  exact spec_aux h₁ (objQIso_hom_naturality i Li αi
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app I))

include hη in
/-- Under the identifications of its first two vertices, the first morphism of the derived cone
triangle of the unit is the derived specialization. -/
theorem unitCone_mor₁ :
    Functor.whiskerLeft (derivedConeTriangle (whiskeredUnit i adj)) Triangle.π₁Toπ₂ ≫
        (unitConeπ₂Iso adj αi αj).hom =
      (unitConeπ₁Iso adj αi).hom ≫ derivedSpecialization Li adj' := by
  refine natTrans_ext_kInjective fun I _ => ?_
  exact comp_aux (unitConeπ₁Iso_hom_app adj αi I) (unitConeπ₂Iso_hom_app adj αi αj I)
    ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
      (CochainComplex.KInjectives.mk I)).comm₁
    (iso_comm_symm (objQIso i Li αi I) (nearbyKInjectiveIso αi αj I)
      (derivedSpecialization_app_Q adj αi αj adj' hη I))

/-- **The derived specialization has a functorial cone**: the third vertex of the derived cone
triangle of the unit of `adj` followed by `i`. -/
def unitFunctorialCone : FunctorialCone (derivedSpecialization Li adj') :=
  FunctorialCone.ofTriangleFunctor (derivedConeTriangle (whiskeredUnit i adj))
    (unitConeπ₁Iso adj αi) (unitConeπ₂Iso adj αi αj) (unitCone_mor₁ adj αi αj adj' hη)
    (derivedConeTriangle_distinguished _)

end Langlands.DerivedCone
