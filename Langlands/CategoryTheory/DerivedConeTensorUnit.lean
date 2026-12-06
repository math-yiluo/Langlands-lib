import Langlands.CategoryTheory.DerivedConeTensor
import Langlands.CategoryTheory.MappingConeTensorUnit
import Langlands.Tactic.KernelCongr

/-!
# The tensor comparison of derived cone triangles at the unit

Let `τ : F ⟶ G` be a natural transformation of additive functors between Grothendieck abelian
closed braided monoidal categories, `T = DerivedCone.derivedConeTriangle τ` its functor of
derived cone triangles, and `derivedConeTensorHom t Λ e : T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)` the tensor
comparison built from chain-level data `t : ChainTensorData τ` and an identification `e` of
`Λ` with `F` on K-flat complexes (module `Langlands.CategoryTheory.DerivedConeTensor`).

Suppose that the chain-level tensorators `t.a`, `t.b` satisfy the unit law with a map
`u : F(𝟙) ⟶ 𝟙` of complexes, that the unit complex is K-flat, and that `υ : Λ(𝟙) ⟶ 𝟙` is
compatible with `u` and the unit comparison of `Q` through `e`. Then the third component of
`derivedConeTensorHom` at `(X, 𝟙)`, followed by the map of derived cone triangles of the right
unitor of `X`, is `T(X)₃ ◁ υ` followed by the right unitor (`derivedConeTensorHom_unit_hom₃`).

The first three results are pastings of commutative diagrams in a monoidal category.
-/

noncomputable section

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

section Paste

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]

/-- A pasting of commutative diagrams in a monoidal category giving the unit law
`θ₁ ≫ ρT = (A ◁ υ) ≫ ρ_A` from naturality in the second variable (`h₁`), a factorization of `ρT`
(`h₂`), a description of `θP` through a comparison `c` (`h₃`, `h₄`), the unit law of `c` (`h₅`,
`h₆`), a retraction (`h₇`) and the compatibility `hυ` of `υ`. -/
theorem unit_paste {A M L₀ L₁ L₂ U Y₀ Y₁ Y₂ Y₃ : 𝒞} {θ₁ : A ⊗ L₀ ⟶ Y₀} {n : Y₀ ⟶ Y₁}
    {θP : A ⊗ L₁ ⟶ Y₁} {m : Y₁ ⟶ Y₂} {mi : Y₂ ⟶ Y₁} {r : Y₂ ⟶ A} {ρT : Y₀ ⟶ A}
    {l : L₀ ⟶ L₁} {eA : L₁ ⟶ L₂} {qu : L₂ ⟶ U} {ε : 𝟙_ 𝒞 ⟶ U} {υ : L₀ ⟶ 𝟙_ 𝒞}
    {f : A ⟶ M} {c : M ⊗ L₂ ⟶ Y₂} {k : M ⊗ U ⟶ Y₃} {q : Y₃ ⟶ M} {cu : M ⟶ A}
    (h₁ : (A ◁ l) ≫ θP = θ₁ ≫ n) (h₂ : ρT = n ≫ m ≫ r)
    (h₃ : θP = (A ◁ eA) ≫ (f ▷ L₂) ≫ c ≫ mi) (h₄ : mi ≫ m = 𝟙 Y₂)
    (h₅ : c ≫ r = (M ◁ qu) ≫ k ≫ q ≫ cu) (h₆ : (M ◁ ε) ≫ k ≫ q = (ρ_ M).hom)
    (h₇ : f ≫ cu = 𝟙 A) (hυ : l ≫ eA ≫ qu = υ ≫ ε) :
    θ₁ ≫ ρT = (A ◁ υ) ≫ (ρ_ A).hom := by
  rw [h₂, ← reassoc_of% h₁, h₃]
  simp only [Category.assoc]
  rw [reassoc_of% h₄, h₅, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc, hυ, whiskerLeft_comp_assoc, whisker_exchange_assoc,
    reassoc_of% h₆, rightUnitor_naturality_assoc, h₇, Category.comp_id]

/-- The unit law `θ ≫ ρT = (A ◁ υ) ≫ ρ_A` transfers along an isomorphism `p : A' ≅ A` compatible
with `θ`, `θ'` and `ρT`, `ρT'`. -/
theorem unit_transfer {A A' L Y Y' : 𝒞} (p : A' ≅ A) {θ : A ⊗ L ⟶ Y} {θ' : A' ⊗ L ⟶ Y'}
    {s : Y' ⟶ Y} {ρT : Y ⟶ A} {ρT' : Y' ⟶ A'} {υ : L ⟶ 𝟙_ 𝒞}
    (h₁ : (p.hom ▷ L) ≫ θ = θ' ≫ s) (h₂ : s ≫ ρT = ρT' ≫ p.hom)
    (H : θ' ≫ ρT' = (A' ◁ υ) ≫ (ρ_ A').hom) :
    θ ≫ ρT = (A ◁ υ) ≫ (ρ_ A).hom := by
  rw [← cancel_epi (p.hom ▷ L), reassoc_of% h₁, h₂, reassoc_of% H, ← whisker_exchange_assoc,
    rightUnitor_naturality]

omit [MonoidalCategory 𝒞] in
/-- A pasting of three commutative squares `n₁`, `n₂`, `n₃` with a factorization `hc` of `c`. -/
theorem cone_paste {S S' A₁ A₂ A₃ A₄ Y B : 𝒞} {tM : S ⟶ A₁} {x : A₁ ⟶ A₂} {cu' : A₂ ⟶ Y}
    {r : Y ⟶ B} {y : A₂ ⟶ A₃} {cu : A₃ ⟶ B} {z : A₁ ⟶ A₄} {q : A₄ ⟶ A₃} {mm : S ⟶ S'}
    {k : S' ⟶ A₄} {c : S ⟶ Y} (hc : c = tM ≫ x ≫ cu') (n₁ : y ≫ cu = cu' ≫ r)
    (n₂ : x ≫ y = z ≫ q) (n₃ : mm ≫ k = tM ≫ z) :
    c ≫ r = mm ≫ k ≫ q ≫ cu := by
  rw [hc, Category.assoc, Category.assoc, ← n₁, ← Category.assoc x, n₂, Category.assoc,
    ← reassoc_of% n₃]

end Paste

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_derivedConeTensorUnit_C : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorUnit_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G}
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C]
  (t : ChainTensorData τ) (Λ : DerivedCategory C ⥤ DerivedCategory D)
  (e : CochainComplex.ιKFlat C ⋙ Q ⋙ Λ ≅
    CochainComplex.ιKFlat C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (u : (F.mapHomologicalComplex (.up ℤ)).obj (𝟙_ (CochainComplex C ℤ)) ⟶
    𝟙_ (CochainComplex D ℤ))
  (ha : ∀ K : CochainComplex C ℤ, t.a K (𝟙_ _) ≫ (F.mapHomologicalComplex (.up ℤ)).map (ρ_ K).hom =
    ((F.mapHomologicalComplex (.up ℤ)).obj K ◁ u) ≫ (ρ_ _).hom)
  (hb : ∀ K : CochainComplex C ℤ, t.b K (𝟙_ _) ≫ (G.mapHomologicalComplex (.up ℤ)).map (ρ_ K).hom =
    ((G.mapHomologicalComplex (.up ℤ)).obj K ◁ u) ≫ (ρ_ _).hom)
  (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat (𝟙_ (CochainComplex C ℤ)))
  (υ : Λ.obj (𝟙_ _) ⟶ 𝟙_ _)
  (hυ : Λ.map (Functor.LaxMonoidal.ε Q) ≫ eApp Λ e ⟨𝟙_ _, hP⟩ ≫ Q.map u =
    υ ≫ Functor.LaxMonoidal.ε Q)

include ha hb hυ in
/-- The unit law for the third component of `derivedConeTensorHom` at a K-injective complex `I`:
followed by the map of derived cone triangles of the right unitor of `Q(I)`, it is
`T(Q I)₃ ◁ υ` followed by the right unitor. -/
theorem derivedConeTensorHom_unit_hom₃_kInjective (I : CochainComplex.KInjectives C) :
    (((derivedConeTensorHom t Λ e).app (Q.obj I.obj)).app (𝟙_ _)).hom₃ ≫
        ((DerivedCone.derivedConeTriangle τ).map (ρ_ (Q.obj I.obj)).hom).hom₃ =
      (((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃ ◁ υ) ≫ (ρ_ _).hom := by
  have : I.obj.IsKInjective := I.property
  let P₀ : CochainComplex.KFlat C := ⟨𝟙_ _, hP⟩
  refine unit_paste
    (θP := (((derivedConeTensorHom t Λ e).app (Q.obj I.obj)).app (Q.obj P₀.obj)).hom₃)
    (n := ((DerivedCone.derivedConeTriangle τ).map
      (Q.obj I.obj ◁ Functor.LaxMonoidal.ε Q)).hom₃)
    (m := ((DerivedCone.derivedConeTriangle τ).map
      (Functor.LaxMonoidal.μ Q I.obj (𝟙_ _))).hom₃)
    (mi := ((DerivedCone.derivedConeTriangle τ).map (μIsoKFlat I.obj P₀).inv).hom₃)
    (r := ((DerivedCone.derivedConeTriangle τ).map (Q.map (ρ_ I.obj).hom)).hom₃)
    (eA := eApp Λ e P₀) (qu := Q.map u) (f := (facApp τ I).hom₃)
    (c := (chainConeTensorHom t I.obj P₀.obj).hom₃)
    (k := (tensorMappingConeTriangleHom ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj)
      (𝟙_ (CochainComplex D ℤ))).hom₃)
    (q := Q.map (CochainComplex.mappingCone.map
      (HomologicalComplex.mapBifunctorMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj)
        (𝟙 (𝟙_ (CochainComplex D ℤ))) (curriedTensor D) (.up ℤ))
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj) (ρ_ _).hom (ρ_ _).hom
      (rightUnitor_comm _)))
    (cu := (coneUnitApp τ I.obj).hom₃) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hυ
  · exact congrArg Pretriangulated.TriangleMorphism.hom₃
      (((derivedConeTensorHom t Λ e).app (Q.obj I.obj)).naturality (Functor.LaxMonoidal.ε Q))
  · rw [← Pretriangulated.comp_hom₃, ← Pretriangulated.comp_hom₃, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun x => ((DerivedCone.derivedConeTriangle τ).map x).hom₃)
      (Functor.LaxMonoidal.right_unitality Q I.obj)
  · exact congrArg Pretriangulated.TriangleMorphism.hom₃ (derivedConeTensorHom_app_app t Λ e I P₀)
  · rw [← Pretriangulated.comp_hom₃, ← Functor.map_comp]
    exact (congrArg (fun x => ((DerivedCone.derivedConeTriangle τ).map x).hom₃)
      (μIsoKFlat I.obj P₀).inv_hom_id).trans
        (congrArg Pretriangulated.TriangleMorphism.hom₃ ((DerivedCone.derivedConeTriangle τ).map_id _))
  · have n₁ := congrArg Pretriangulated.TriangleMorphism.hom₃
      (coneUnitApp_naturality τ (ρ_ I.obj).hom)
    have n₂ := triangleMap_comp_eq (t.comm I.obj (𝟙_ _))
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).naturality (ρ_ I.obj).hom).symm
      (mapBifunctorMap_interchange
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj) u)
      (rightUnitor_comm ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj))
      (ha I.obj) (hb I.obj)
    have n₃ := congrArg Pretriangulated.TriangleMorphism.hom₃
      (tensorMappingConeTriangleHom_naturality_right
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj) u)
    refine cone_paste rfl n₁ ?_ n₃
    have h := congrArg (fun φ => (Q.mapTriangle.map φ).hom₃) n₂
    simp only [Functor.map_comp, Pretriangulated.comp_hom₃] at h
    kexact h
  · exact tensorMappingConeTriangleHom_unit_hom₃ _
  · have h := DerivedCone.derivedConeTriangleUnit_app_of_isKInjective τ I.obj
    exact congrArg Pretriangulated.TriangleMorphism.hom₃
      ((congrArg (facApp τ I ≫ ·) h).trans
        (Iso.hom_inv_id_app (DerivedCone.derivedConeTriangleFac τ) I))

include ha hb hυ in
/-- **The unit law for the third component of `derivedConeTensorHom`.** Under the unit laws `ha`,
`hb` of the chain-level tensorators with `u`, K-flatness of the unit complex and the
compatibility `hυ` of `υ : Λ(𝟙) ⟶ 𝟙`, the third component of `derivedConeTensorHom` at
`(X, 𝟙)` followed by the map of derived cone triangles of the right unitor of `X` is
`T(X)₃ ◁ υ` followed by the right unitor. -/
theorem derivedConeTensorHom_unit_hom₃ (X : DerivedCategory C) :
    (((derivedConeTensorHom t Λ e).app X).app (𝟙_ _)).hom₃ ≫
        ((DerivedCone.derivedConeTriangle τ).map (ρ_ X).hom).hom₃ =
      (((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ◁ υ) ≫ (ρ_ _).hom := by
  have := Localization.essSurj (CochainComplex.KInjectives.ι ⋙ Q)
    (CochainComplex.KInjectives.quasiIso C)
  let φ := (CochainComplex.KInjectives.ι ⋙ Q).objObjPreimageIso X
  refine unit_transfer (Triangle.π₃.mapIso ((DerivedCone.derivedConeTriangle τ).mapIso φ))
    (s := ((DerivedCone.derivedConeTriangle τ).map (φ.hom ▷ 𝟙_ _)).hom₃) ?_ ?_
    (derivedConeTensorHom_unit_hom₃_kInjective t Λ e u ha hb hP υ hυ _)
  · exact congrArg Pretriangulated.TriangleMorphism.hom₃
      (NatTrans.congr_app ((derivedConeTensorHom t Λ e).naturality φ.hom) (𝟙_ _))
  · have h := congrArg (fun x => ((DerivedCone.derivedConeTriangle τ).map x).hom₃)
      (rightUnitor_naturality φ.hom)
    simp only [Functor.map_comp, Pretriangulated.comp_hom₃] at h
    kexact h

end Langlands.DerivedTensorCone
