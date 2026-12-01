import Langlands.MathlibBase
import Langlands.CategoryTheory.FunctorialConeOfTriangle
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective

/-!
# The derived cone triangle of a natural transformation of additive functors

Let `τ : F ⟶ G` be a natural transformation of additive functors between abelian categories, the
source with K-injective resolutions. The mapping cone triangles of the morphisms of complexes
`τ_K : F K ⟶ G K` are functorial in the complex `K` (`mappingConeTriangleFunctor`). On K-injective
complexes their images in the derived category send quasi-isomorphisms to isomorphisms, so they
descend to a functor `derivedConeTriangle τ` from the derived category to distinguished triangles.
Its first two vertices are the right derived functors of `F` and `G` and its first morphism is the
right derived natural transformation of `τ`. Hence that natural transformation has a functorial
cone (`rightDerivedFunctorialCone`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

section ChainLevel

private lemma mappingCone_map_congr {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm =
      CochainComplex.mappingCone.map φ₁ φ₂ a' b' (by rw [← ha, ← hb]; exact comm) := by
  subst ha hb
  rfl

/-- The mapping cone triangles `F K ⟶ G K ⟶ cone (τ_K) ⟶ F K[1]` of the morphisms of complexes
`τ_K : F K ⟶ G K`, as a functor of the complex `K`. -/
def mappingConeTriangleFunctor : CochainComplex C ℤ ⥤ Triangle (CochainComplex D ℤ) where
  obj K := CochainComplex.mappingCone.triangle
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)
  map {K L} f := CochainComplex.mappingCone.triangleMap _ _
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm
  map_id K := by
    refine Triangle.hom_ext _ _ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map_id K)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map_id K) ?_
    exact (mappingCone_map_congr _ _ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map_id K)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map_id K)
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality (𝟙 K)).symm).trans
        (CochainComplex.mappingCone.map_id _)
  map_comp f g := by
    refine Triangle.hom_ext _ _ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp f g)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp f g) ?_
    exact (mappingCone_map_congr _ _ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp f g)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp f g)
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality (f ≫ g)).symm).trans
        (CochainComplex.mappingCone.map_comp _ _ _ _ _
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm _ _
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality g).symm)

end ChainLevel

variable [HasDerivedCategory C] [HasDerivedCategory D]

/-- The images in the derived category of the mapping cone triangles of `τ` on the K-injective
complexes. -/
def kInjectiveConeTriangle : CochainComplex.KInjectives C ⥤ Triangle (DerivedCategory D) :=
  CochainComplex.KInjectives.ι ⋙ mappingConeTriangleFunctor τ ⋙ DerivedCategory.Q.mapTriangle

omit [HasDerivedCategory C] in
theorem kInjectiveConeTriangle_distinguished (I : CochainComplex.KInjectives C) :
    (kInjectiveConeTriangle τ).obj I ∈ distTriang (DerivedCategory D) :=
  DerivedCategory.mappingCone_triangle_distinguished _

omit [HasDerivedCategory C] in
theorem isInvertedBy_kInjectiveConeTriangle :
    (CochainComplex.KInjectives.quasiIso C).IsInvertedBy (kInjectiveConeTriangle τ) := by
  intro K L f hf
  have hK : K.obj.IsKInjective := K.property
  have hL : L.obj.IsKInjective := L.property
  have hf' : QuasiIso f.hom := by
    simpa [CochainComplex.KInjectives.quasiIso, MorphismProperty.inverseImage_iff,
      HomologicalComplex.mem_quasiIso_iff] using hf
  have he := (CochainComplex.IsKInjective.quasiIso_iff f.hom).1 hf'
  have h₁ : IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (HomologicalComplex.mem_quasiIso_iff _).1 (homotopyEquivalences_le_quasiIso _ _ _
      (F.homotopyEquivalences_mapHomologicalComplex_map _ he))
  have h₂ : IsIso (DerivedCategory.Q.map
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (HomologicalComplex.mem_quasiIso_iff _).1 (homotopyEquivalences_le_quasiIso _ _ _
      (G.homotopyEquivalences_mapHomologicalComplex_map _ he))
  have h₃ : IsIso ((kInjectiveConeTriangle τ).map f).hom₃ :=
    isIso₃_of_isIso₁₂ ((kInjectiveConeTriangle τ).map f) (kInjectiveConeTriangle_distinguished τ K)
      (kInjectiveConeTriangle_distinguished τ L) h₁ h₂
  exact Triangle.isIso_of_isIsos _ h₁ h₂ h₃

variable [HasKInjectiveResolutions C]

/-- The derived cone triangle of `τ`: the functor from the derived category of `C` to the
triangles of the derived category of `D` that sends the image of a K-injective complex `I` to the
image of the mapping cone triangle of `τ_I`. -/
def derivedConeTriangle : DerivedCategory C ⥤ Triangle (DerivedCategory D) :=
  Localization.lift (kInjectiveConeTriangle τ) (isInvertedBy_kInjectiveConeTriangle τ)
    (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)

/-- On the K-injective complexes the derived cone triangle is the image of the mapping cone
triangle. -/
def derivedConeTriangleFac :
    (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ derivedConeTriangle τ ≅
      kInjectiveConeTriangle τ :=
  Localization.fac _ _ _

theorem derivedConeTriangle_distinguished (X : DerivedCategory C) :
    (derivedConeTriangle τ).obj X ∈ distTriang (DerivedCategory D) := by
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective X
  exact isomorphic_distinguished _
    (kInjectiveConeTriangle_distinguished τ (CochainComplex.KInjectives.mk I)) _
    ((derivedConeTriangle τ).mapIso e ≪≫
      (derivedConeTriangleFac τ).app (CochainComplex.KInjectives.mk I))

/-- Natural transformations of functors on the derived category of `C` are equal when they agree
on the images of the K-injective complexes. -/
theorem natTrans_ext_kInjective {E : Type*} [Category* E] {A B : DerivedCategory C ⥤ E}
    {φ ψ : A ⟶ B}
    (h : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      φ.app (DerivedCategory.Q.obj I) = ψ.app (DerivedCategory.Q.obj I)) : φ = ψ :=
  Localization.natTrans_ext (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) fun I =>
      haveI : I.obj.IsKInjective := I.property
      h I.obj

section RightDerived

theorem paste₃ {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : 𝒞} {a₁ : X₀ ⟶ X₁}
    {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ X₃} {b₁ : Y₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂} {b₃ : Y₂ ⟶ Y₃} {v₀ : X₀ ⟶ Y₀}
    {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂} {v₃ : X₃ ⟶ Y₃} (h₁ : v₀ ≫ b₁ = a₁ ≫ v₁)
    (h₂ : v₁ ≫ b₂ = a₂ ≫ v₂) (h₃ : v₂ ≫ b₃ = a₃ ≫ v₃) :
    v₀ ≫ b₁ ≫ b₂ ≫ b₃ = (a₁ ≫ a₂ ≫ a₃) ≫ v₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

theorem paste₂ {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ Y₀ Y₁ Y₂ : 𝒞} {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂}
    {b₁ : Y₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂}
    (h₁ : v₀ ≫ b₁ = a₁ ≫ v₁) (h₂ : v₁ ≫ b₂ = a₂ ≫ v₂) : v₀ ≫ b₁ ≫ b₂ = (a₁ ≫ a₂) ≫ v₂ := by
  rw [reassoc_of% h₁, h₂]
  simp only [Category.assoc]

theorem iso_comm_symm {𝒞 : Type*} [Category* 𝒞] {A A' B B' : 𝒞} {m : A ⟶ B} {r : A' ⟶ B'}
    (e₁ : A ≅ A') (e₂ : B ≅ B') (h : m ≫ e₂.hom = e₁.hom ≫ r) : r ≫ e₂.inv = e₁.inv ≫ m := by
  rw [← cancel_epi e₁.hom, ← Category.assoc, ← h]
  simp

theorem comp_aux {𝒞 : Type*} [Category* 𝒞] {A B E E' R R' : 𝒞} {m : A ⟶ B} {p₂ : B ⟶ E'}
    {x₂ : E' ⟶ R'} {p₁ : A ⟶ E} {q : E ⟶ E'} {x₁ : E ⟶ R} {r : R ⟶ R'} {e₁ : A ⟶ R}
    {e₂ : B ⟶ R'} (h₁ : e₁ = p₁ ≫ x₁) (h₂ : e₂ = p₂ ≫ x₂) (hc : m ≫ p₂ = p₁ ≫ q)
    (hn : q ≫ x₂ = x₁ ≫ r) : m ≫ e₂ = e₁ ≫ r := by
  subst h₁ h₂
  rw [reassoc_of% hc, hn, Category.assoc]

variable (F) in
/-- The inverse of `Functor.rightDerivedFunctorObjQIso`, in terms of the unit of the right derived
functor. -/
theorem rightDerivedFunctorObjQIso_inv (I : CochainComplex C ℤ) [I.IsKInjective] :
    (F.rightDerivedFunctorObjQIso I).inv =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        F.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≫
        F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).hom.app I) := by
  simp [Functor.rightDerivedFunctorObjQIso]

variable (F) in
/-- `Functor.rightDerivedFunctorObjQIso` is natural in the K-injective complex. -/
theorem rightDerivedFunctorObjQIso_inv_naturality {I J : CochainComplex C ℤ} [I.IsKInjective]
    [J.IsKInjective] (f : I ⟶ J) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
        (F.rightDerivedFunctorObjQIso J).inv =
      (F.rightDerivedFunctorObjQIso I).inv ≫ F.rightDerivedFunctor.map (DerivedCategory.Q.map f) := by
  rw [rightDerivedFunctorObjQIso_inv, rightDerivedFunctorObjQIso_inv]
  have h₁ : DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
        (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :=
    (DerivedCategory.quotientCompQhIso D).inv.naturality _
  have h₂ : DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        F.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj J) =
      F.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≫
        F.rightDerivedFunctor.map (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)) :=
    F.rightDerivedFunctorUnit.naturality
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)
  have h₃ : F.rightDerivedFunctor.map (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)) ≫
        F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).hom.app J) =
      F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).hom.app I) ≫
        F.rightDerivedFunctor.map (DerivedCategory.Q.map f) :=
    (F.rightDerivedFunctor.map_comp _ _).symm.trans
      ((congrArg F.rightDerivedFunctor.map
        (DerivedCategory.quotientCompQhIso_hom_naturality f)).trans
        (F.rightDerivedFunctor.map_comp _ _))
  exact paste₃ h₁ h₂ h₃

variable (F) in
/-- `Functor.rightDerivedFunctorObjQIso` is natural in the K-injective complex. -/
theorem rightDerivedFunctorObjQIso_hom_naturality {I J : CochainComplex C ℤ} [I.IsKInjective]
    [J.IsKInjective] (f : I ⟶ J) :
    F.rightDerivedFunctor.map (DerivedCategory.Q.map f) ≫ (F.rightDerivedFunctorObjQIso J).hom =
      (F.rightDerivedFunctorObjQIso I).hom ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
  iso_comm_symm (F.rightDerivedFunctorObjQIso I).symm (F.rightDerivedFunctorObjQIso J).symm
    (rightDerivedFunctorObjQIso_inv_naturality F f)

/-- `Functor.rightDerivedFunctorObjQIso` is natural in the functor. -/
theorem rightDerivedFunctorObjQIso_inv_natTrans (I : CochainComplex C ℤ) [I.IsKInjective] :
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app I) ≫
        (G.rightDerivedFunctorObjQIso I).inv =
      (F.rightDerivedFunctorObjQIso I).inv ≫
        (Functor.rightDerivedFunctorNatTrans τ).app (DerivedCategory.Q.obj I) := by
  rw [rightDerivedFunctorObjQIso_inv, rightDerivedFunctorObjQIso_inv]
  have h₁ : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app I) ≫
        (DerivedCategory.quotientCompQhIso D).inv.app
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app I)) :=
    (DerivedCategory.quotientCompQhIso D).inv.naturality _
  have h₂ : DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app I)) ≫
        G.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) =
      F.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≫
        (Functor.rightDerivedFunctorNatTrans τ).app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) :=
    (Functor.rightDerivedNatTrans_app F.rightDerivedFunctor G.rightDerivedFunctor
      F.rightDerivedFunctorUnit G.rightDerivedFunctorUnit
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (Functor.whiskerRight (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ))
        DerivedCategory.Qh)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)).symm
  have h₃ : (Functor.rightDerivedFunctorNatTrans τ).app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) ≫
        G.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).hom.app I) =
      F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).hom.app I) ≫
        (Functor.rightDerivedFunctorNatTrans τ).app (DerivedCategory.Q.obj I) :=
    ((Functor.rightDerivedFunctorNatTrans τ).naturality _).symm
  exact paste₃ h₁ h₂ h₃

variable (F) in
/-- The right derived functor of `F` on the K-injective complexes: `R(F)(Q I) ≅ Q (F I)`,
naturally in the K-injective complex `I`. -/
def rightDerivedFunctorKInjectivesIso :
    (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ F.rightDerivedFunctor ≅
      CochainComplex.KInjectives.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  Iso.symm (NatIso.ofComponents
    (F := CochainComplex.KInjectives.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    (G := (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ F.rightDerivedFunctor)
    (fun I => haveI : I.obj.IsKInjective := I.property; (F.rightDerivedFunctorObjQIso I.obj).symm)
    (fun {I J} f => by
      have : I.obj.IsKInjective := I.property
      have : J.obj.IsKInjective := J.property
      exact rightDerivedFunctorObjQIso_inv_naturality F f.hom))

instance : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C)
    (CochainComplex.KInjectives.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) F.rightDerivedFunctor :=
  ⟨rightDerivedFunctorKInjectivesIso F⟩

instance : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) (kInjectiveConeTriangle τ) (derivedConeTriangle τ) :=
  ⟨derivedConeTriangleFac τ⟩

/-- The first vertices of the mapping cone triangles of `τ` on the K-injective complexes. -/
def kInjectiveConeTriangleπ₁Iso :
    kInjectiveConeTriangle τ ⋙ Triangle.π₁ ≅
      CochainComplex.KInjectives.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The second vertices of the mapping cone triangles of `τ` on the K-injective complexes. -/
def kInjectiveConeTriangleπ₂Iso :
    kInjectiveConeTriangle τ ⋙ Triangle.π₂ ≅
      CochainComplex.KInjectives.ι ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The first vertex of the derived cone triangle is the right derived functor of `F`. -/
def derivedConeTriangleπ₁Iso : derivedConeTriangle τ ⋙ Triangle.π₁ ≅ F.rightDerivedFunctor :=
  Localization.liftNatIso (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) (kInjectiveConeTriangle τ ⋙ Triangle.π₁)
    (CochainComplex.KInjectives.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) _ _ (kInjectiveConeTriangleπ₁Iso τ)

/-- The second vertex of the derived cone triangle is the right derived functor of `G`. -/
def derivedConeTriangleπ₂Iso : derivedConeTriangle τ ⋙ Triangle.π₂ ≅ G.rightDerivedFunctor :=
  Localization.liftNatIso (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) (kInjectiveConeTriangle τ ⋙ Triangle.π₂)
    (CochainComplex.KInjectives.ι ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) _ _ (kInjectiveConeTriangleπ₂Iso τ)

theorem derivedConeTriangleπ₁Iso_hom_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleπ₁Iso τ).hom.app (DerivedCategory.Q.obj I) =
      ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₁ ≫
        (F.rightDerivedFunctorObjQIso I).inv := by
  refine (Localization.liftNatTrans_app (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) _ _ _ _ _ (CochainComplex.KInjectives.mk I)).trans ?_
  change ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₁ ≫ 𝟙 _ ≫
    (F.rightDerivedFunctorObjQIso I).inv = _
  exact congrArg (_ ≫ ·) (Category.id_comp _)

theorem derivedConeTriangleπ₂Iso_hom_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleπ₂Iso τ).hom.app (DerivedCategory.Q.obj I) =
      ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₂ ≫
        (G.rightDerivedFunctorObjQIso I).inv := by
  refine (Localization.liftNatTrans_app (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) _ _ _ _ _ (CochainComplex.KInjectives.mk I)).trans ?_
  change ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₂ ≫ 𝟙 _ ≫
    (G.rightDerivedFunctorObjQIso I).inv = _
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- Under the identifications of its first two vertices with the right derived functors of `F`
and `G`, the first morphism of the derived cone triangle is the right derived natural
transformation of `τ`. -/
theorem derivedConeTriangle_mor₁ :
    Functor.whiskerLeft (derivedConeTriangle τ) Triangle.π₁Toπ₂ ≫ (derivedConeTriangleπ₂Iso τ).hom =
      (derivedConeTriangleπ₁Iso τ).hom ≫ Functor.rightDerivedFunctorNatTrans τ := by
  refine natTrans_ext_kInjective fun I _ => ?_
  exact comp_aux (derivedConeTriangleπ₁Iso_hom_app τ I) (derivedConeTriangleπ₂Iso_hom_app τ I)
    ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).comm₁
    (rightDerivedFunctorObjQIso_inv_natTrans τ I)

/-- **The right derived natural transformation of `τ : F ⟶ G` has a functorial cone**: the third
vertex of the derived cone triangle. -/
def rightDerivedFunctorialCone : FunctorialCone (Functor.rightDerivedFunctorNatTrans τ) :=
  FunctorialCone.ofTriangleFunctor (derivedConeTriangle τ) (derivedConeTriangleπ₁Iso τ)
    (derivedConeTriangleπ₂Iso τ) (derivedConeTriangle_mor₁ τ) (derivedConeTriangle_distinguished τ)

end RightDerived

end Langlands.DerivedCone
