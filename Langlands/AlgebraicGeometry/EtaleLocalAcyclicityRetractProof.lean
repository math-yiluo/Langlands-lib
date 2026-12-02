import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry

open Etale in
/-- Maps out of the geometric stalk agree once they agree on the germs at the objects of an
initial diagram of pointed étale neighbourhoods. -/
theorem sectionCone_sheafFiber_hom_ext
    {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {s : Spec (.of Ω) ⟶ S} {I : Type u} [Category.{u} I]
    {N : I ⥤ (Scheme.pointSmallEtale s).fiber.Elements} {g : T ⟶ S}
    (c : PointedEtaleSectionCone g N) (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
    {Y : AddCommGrpCat.{u + 1}} {a b : (Scheme.pointSmallEtale s).sheafFiber.obj F ⟶ Y}
    (h : ∀ i : I, (Scheme.pointSmallEtale s).toPresheafFiber (N.obj i).1 (N.obj i).2 F.obj ≫ a =
      (Scheme.pointSmallEtale s).toPresheafFiber (N.obj i).1 (N.obj i).2 F.obj ≫ b) :
    a = b := by
  have : N.Initial := c.initial
  let hk : IsColimit (((Scheme.pointSmallEtale s).presheafFiberCocone F.obj).whisker N.op) :=
    (Functor.Final.isColimitWhiskerEquiv N.op _).symm
      ((Scheme.pointSmallEtale s).isColimitPresheafFiberCocone F.obj)
  exact hk.hom_ext (fun i => h i.unop)

/-- Naturality of the identification of global sections with sections over a terminal
object of the small étale site. -/
private theorem sectionsTerminal_inv_naturality {T : Scheme.{u}} {U : T.Etale} (hU : IsTerminal U)
    {P Q : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (ψ : P ⟶ Q) :
    ψ.hom.app (op U) ≫
        (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1} hU).inv.app Q =
      (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1} hU).inv.app P ≫
        (Sheaf.Γ T.smallEtaleTopology AddCommGrpCat.{u + 1}).map ψ :=
  (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1} hU).inv.naturality ψ

/-- A pasting of three commutative squares in a category. -/
private theorem comp_chain {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ Y₁ Y₃ Y₄ : C}
    {a : X₀ ⟶ X₁} {u' : X₁ ⟶ X₂} {m' : X₂ ⟶ X₃} {e' : X₃ ⟶ X₄} {u : X₀ ⟶ Y₁}
    {w : Y₁ ⟶ X₂} {m : Y₁ ⟶ Y₃} {z : Y₃ ⟶ X₃} {e : Y₃ ⟶ Y₄} {γ : Y₄ ⟶ X₄}
    (hu : a ≫ u' = u ≫ w) (hn : m ≫ z = w ≫ m') (hk : z ≫ e' = e ≫ γ) :
    a ≫ (u' ≫ m' ≫ e') = (u ≫ m ≫ e) ≫ γ := by
  rw [← Category.assoc, hu, Category.assoc, ← Category.assoc w, ← hn]
  simp only [Category.assoc, hk]

open Etale in
/-- The composite defining restriction along a section is natural in the sheaf, for any
terminal object of the small étale site. -/
private theorem restrictionComposite_naturality {S T : Scheme.{u}} (g : T ⟶ S) {U : T.Etale}
    (hU : IsTerminal U) {V : S.Etale} (σ : U ⟶ g.Etale.obj V)
    {F F' : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ F') :
    φ.hom.app (op V) ≫
        (((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app F').hom.app (op V) ≫
          ((upperStar AddCommGrpCat.{u + 1} g).obj F').obj.map σ.op ≫
          (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1} hU).inv.app
            _) =
      (((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app F).hom.app (op V) ≫
          ((upperStar AddCommGrpCat.{u + 1} g).obj F).obj.map σ.op ≫
          (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1} hU).inv.app
            _) ≫
        (Sheaf.Γ T.smallEtaleTopology AddCommGrpCat.{u + 1}).map
          ((upperStar AddCommGrpCat.{u + 1} g).map φ) := by
  have hu := congrArg (fun ψ ↦ ψ.hom.app (op V))
    ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.naturality φ)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.id_map,
    Functor.comp_map] at hu
  exact comp_chain hu (((upperStar AddCommGrpCat.{u + 1} g).map φ).hom.naturality σ.op)
    (sectionsTerminal_inv_naturality hU ((upperStar AddCommGrpCat.{u + 1} g).map φ))

open Etale in
/-- Restriction of sections along a pointed section cone is natural in the sheaf. -/
theorem sectionCone_restriction_naturality
    {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {s : Spec (.of Ω) ⟶ S} {I : Type u} [Category.{u} I]
    {N : I ⥤ (Scheme.pointSmallEtale s).fiber.Elements} {g : T ⟶ S}
    (c : PointedEtaleSectionCone g N)
    {F F' : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ F') (i : I) :
    φ.hom.app (op (N.obj i).1) ≫ c.restriction F' i =
      c.restriction F i ≫ (Sheaf.Γ T.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((upperStar AddCommGrpCat.{u + 1} g).map φ) :=
  restrictionComposite_naturality g _ (c.section_ i) φ

/-- Two commutative squares pasted along a common edge. -/
private theorem comp_chain₂ {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₁ Y₂ : C}
    {a : X₀ ⟶ X₁} {e' : X₁ ⟶ X₂} {R' : X₂ ⟶ X₃} {e : X₀ ⟶ Y₁} {b : Y₁ ⟶ X₂}
    {R : Y₁ ⟶ Y₂} {c : Y₂ ⟶ X₃} (h₁ : a ≫ e' = e ≫ b) (h₂ : b ≫ R' = R ≫ c) :
    a ≫ (e' ≫ R') = (e ≫ R) ≫ c := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- A triangle and a square giving the naturality of a map out of a colimit. -/
private theorem comp_chain₃ {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₁ Y₂ : C}
    {p : X₀ ⟶ X₁} {M : X₁ ⟶ X₂} {r' : X₂ ⟶ Y₂} {A : X₀ ⟶ X₃} {p' : X₃ ⟶ X₂}
    {R' : X₃ ⟶ Y₂} {R : X₀ ⟶ Y₁} {r : X₁ ⟶ Y₁} {γ : Y₁ ⟶ Y₂}
    (h₁ : p ≫ M = A ≫ p') (h₂ : p' ≫ r' = R') (h₃ : A ≫ R' = R ≫ γ) (h₄ : p ≫ r = R) :
    p ≫ (M ≫ r') = p ≫ (r ≫ γ) := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, h₃, ← h₄, Category.assoc]

open Etale in
/-- Restrictions along a pointed section cone are natural in the sheaf. -/
theorem sectionCone_isRestriction_naturality
    {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {s : Spec (.of Ω) ⟶ S} {I : Type u} [Category.{u} I]
    {N : I ⥤ (Scheme.pointSmallEtale s).fiber.Elements} {g : T ⟶ S}
    (c : PointedEtaleSectionCone g N)
    {F F' : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ F')
    {r : (Scheme.pointSmallEtale s).sheafFiber.obj F ⟶
      (Sheaf.Γ T.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        ((upperStar AddCommGrpCat.{u + 1} g).obj F)}
    {r' : (Scheme.pointSmallEtale s).sheafFiber.obj F' ⟶
      (Sheaf.Γ T.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        ((upperStar AddCommGrpCat.{u + 1} g).obj F')}
    (hr : c.IsRestriction F r) (hr' : c.IsRestriction F' r') :
    (Scheme.pointSmallEtale s).sheafFiber.map φ ≫ r' =
      r ≫ (Sheaf.Γ T.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((upperStar AddCommGrpCat.{u + 1} g).map φ) := by
  apply sectionCone_sheafFiber_hom_ext c F
  intro i
  exact comp_chain₃
    ((Scheme.pointSmallEtale s).toPresheafFiber_naturality φ.hom (N.obj i).1 (N.obj i).2)
    (hr' i) (sectionCone_restriction_naturality c φ i) (hr i)

open Etale in
/-- The pullback map on global sections is natural in the sheaf. -/
theorem globalSectionsUpperStarMap_naturality_addCommGrp {X Y : Scheme.{u}} (p : X ⟶ Y)
    {F F' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ F') :
    (Sheaf.Γ Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map φ ≫
        globalSectionsUpperStarMap AddCommGrpCat.{u + 1} p F' =
      globalSectionsUpperStarMap AddCommGrpCat.{u + 1} p F ≫
        (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).map
          ((upperStar AddCommGrpCat.{u + 1} p).map φ) :=
  comp_chain₂
    ((Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology AddCommGrpCat.{u + 1}
      terminalIsTerminal).hom.naturality φ)
    (restrictionComposite_naturality p terminalIsTerminal
      (Limits.PreservesTerminal.iso p.Etale).inv φ)

/-- The canonical map `G_x ⟶ Γ(X_(x) ×_{S_(f x)} t, G)` of local acyclicity is natural in the
abelian sheaf `G`. -/
theorem localAcyclicityAlpha_naturality {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f))
    {G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : G ⟶ G') :
    (Scheme.pointSmallEtale x).sheafFiber.map φ ≫ Etale.localAcyclicityAlpha f x t G' =
      Etale.localAcyclicityAlpha f x t G ≫
        (Sheaf.Γ (Etale.localAcyclicityFiber f x t).smallEtaleTopology
          AddCommGrpCat.{u + 1}).map
          ((Etale.upperStar AddCommGrpCat.{u + 1}
            (pullback.fst (Etale.localAcyclicityStrictMap f x) t ≫
              Scheme.strictHenselizationStructuralMap x)).map φ) := by
  have hR := sectionCone_isRestriction_naturality (Etale.strictLocalSectionCone x) φ
    (Classical.choose_spec ((Etale.strictLocalSectionCone x).existsUnique_restriction G)).1
    (Classical.choose_spec ((Etale.strictLocalSectionCone x).existsUnique_restriction G')).1
  have hγ := globalSectionsUpperStarMap_naturality_addCommGrp
    (pullback.fst (Etale.localAcyclicityStrictMap f x) t)
    ((Etale.upperStar AddCommGrpCat.{u + 1} (Scheme.strictHenselizationStructuralMap x)).map φ)
  let Γ' := Sheaf.Γ (Etale.localAcyclicityFiber f x t).smallEtaleTopology AddCommGrpCat.{u + 1}
  have hc := (Γ'.map_comp _ _).symm.trans ((congrArg Γ'.map
    ((Etale.upperStarComp AddCommGrpCat.{u + 1}
      (pullback.fst (Etale.localAcyclicityStrictMap f x) t)
      (Scheme.strictHenselizationStructuralMap x)).inv.naturality φ)).trans
    (Γ'.map_comp _ _))
  exact comp_chain hR hγ.symm hc

/-- A retract of an isomorphism in the arrow category is an isomorphism. -/
private theorem isIso_of_retractArrow {C : Type*} [Category C] {A B A' B' : C}
    {α : A ⟶ B} {α' : A' ⟶ B'} {i₁ : A ⟶ A'} {i₂ : B ⟶ B'} {r₁ : A' ⟶ A} {r₂ : B' ⟶ B}
    (hi : i₁ ≫ α' = α ≫ i₂) (hr : r₁ ≫ α = α' ≫ r₂) (h₁ : i₁ ≫ r₁ = 𝟙 A)
    (h₂ : i₂ ≫ r₂ = 𝟙 B) [IsIso α'] : IsIso α :=
  ⟨⟨i₂ ≫ inv α' ≫ r₁,
    by rw [← Category.assoc, ← hi, Category.assoc, IsIso.hom_inv_id_assoc, h₁],
    by rw [Category.assoc, Category.assoc, hr, IsIso.inv_hom_id_assoc, h₂]⟩⟩

/-- A retract of a zero object is zero. -/
private theorem isZero_of_retract {C : Type*} [Category C] [HasZeroMorphisms C] {A B : C}
    {i : A ⟶ B} {r : B ⟶ A} (h : i ≫ r = 𝟙 A) (hB : IsZero B) : IsZero A :=
  (IsZero.iff_id_eq_zero A).2 (by rw [← h, hB.eq_zero_of_src r, comp_zero])

/-- A functor carries a retraction to a retraction. -/
private theorem map_retract {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    {i : A ⟶ B} {r : B ⟶ A} (h : i ≫ r = 𝟙 A) : F.map i ≫ F.map r = 𝟙 (F.obj A) :=
  (F.map_comp i r).symm.trans ((congrArg F.map h).trans (F.map_id A))

/-- Local acyclicity relative to a sheaf passes to its retracts. -/
theorem locallyAcyclicRetract : LocallyAcyclicRetractStatement.{u} := by
  intro X S f Ω _ _ x G G' i r hir hG' Ω' _ _ t
  obtain ⟨hiso, hq⟩ := hG' Ω' t
  let P := Etale.upperStar AddCommGrpCat.{u + 1}
    (pullback.fst (Etale.localAcyclicityStrictMap f x) t ≫
      Scheme.strictHenselizationStructuralMap x)
  refine ⟨?_, fun q hq0 => ?_⟩
  · let Γ' := Sheaf.Γ (Etale.localAcyclicityFiber f x t).smallEtaleTopology
      AddCommGrpCat.{u + 1}
    exact isIso_of_retractArrow (localAcyclicityAlpha_naturality f x t i)
      (localAcyclicityAlpha_naturality f x t r)
      (map_retract (Scheme.pointSmallEtale x).sheafFiber hir)
      (map_retract (P ⋙ Γ') hir)
  · let K := P ⋙ DerivedCategory.singleFunctor _ 0 ⋙
      Etale.cohomology AddCommGrpCat.{u + 1} (Etale.localAcyclicityFiber f x t) (q : ℤ)
    exact isZero_of_retract (map_retract K hir) (hq q hq0)

end Langlands.AlgebraicGeometry
