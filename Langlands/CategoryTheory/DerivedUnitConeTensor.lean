import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedConeTensor
import Langlands.CategoryTheory.DerivedUnitConeComputation
import Langlands.CategoryTheory.DerivedCounitOnComplexes
import WeilConjectures.CategoryTheory.Adjunction.KunnethMap
import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction

/-!
# Tensor comparison for the cone of a whiskered unit

For an adjunction `j ⊣ r` and a functor `i` between Grothendieck abelian closed braided monoidal
categories, with `i` lax monoidal and `j` monoidal on complexes, `unitConeTensorHom` is the
morphism of triangles `T(K) ⊗ Li(X) ⟶ T(K ⊗ X)` of `derivedConeTensorHom` for the whiskered unit
`i ⟶ (j ⋙ r) ⋙ i`, where `T` is its derived cone triangle and `Li` is computed by `i` on
complexes. Under the identifications of the first two vertices of `T` with `Li` and
`Lj ⋙ R(r) ⋙ Li` (`DerivedCone.unitConeπ₁Iso`, `DerivedCone.unitConeπ₂Iso`), its first component
is the tensorator of `Li` (`unitConeTensorHom_hom₁`) and its second component is the tensorator of
`Li` followed by `Li` of the projection morphism of `Lj ⊣ R(r)` and of `R(r)` of the tensorator of
`Lj` (`unitConeTensorHom_hom₂`).
-/

noncomputable section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

section Projection

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [MonoidalCategory 𝒞] [MonoidalCategory 𝒟]
  {F : 𝒟 ⥤ 𝒞} {G : 𝒞 ⥤ 𝒟} (adj : F ⊣ G) [F.Monoidal]

/-- The unit of `F ⊣ G` at `K`, tensored with `P`, followed by the projection morphism and by
`G` of the tensorator of `F`, is the unit at `K ⊗ P`. -/
theorem unit_whiskerRight_projectionMorphism_map_μ (K P : 𝒟) :
    adj.unit.app K ▷ P ≫ adj.projectionMorphism (F.obj K) P ≫
        G.map (Functor.LaxMonoidal.μ F K P) = adj.unit.app (K ⊗ P) := by
  rw [Adjunction.projectionMorphism, Adjunction.homEquiv_unit, Category.assoc,
    ← Functor.map_comp]
  refine (adj.unit_naturality_assoc _ _).symm.trans ?_
  rw [← Functor.map_comp]
  simp only [Category.assoc, Functor.id_obj]
  erw [← Functor.OplaxMonoidal.δ_natural_left_assoc]
  rw [← comp_whiskerRight_assoc,
    Adjunction.left_triangle_components, id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The image of the projection morphism under `F`, followed by the counit, is the comonoidal
structure of `F` followed by the counit tensored with `F B`. -/
theorem map_projectionMorphism_comp_counit (A : 𝒞) (B : 𝒟) :
    F.map (adj.projectionMorphism A B) ≫ adj.counit.app (A ⊗ F.obj B) =
      Functor.OplaxMonoidal.δ F (G.obj A) B ≫ adj.counit.app A ▷ F.obj B := by
  rw [Adjunction.projectionMorphism]
  exact (Adjunction.homEquiv_counit adj _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)

/-- The image under `F` of the projection morphism at `(F K, P)` followed by `G` of the tensorator
of `F`, composed with the counit, is the comonoidal structure of `F`, the counit at `F K` tensored
with `F P`, and the tensorator of `F`. -/
theorem map_projectionMorphism_map_μ_comp_counit (K P : 𝒟) :
    F.map (adj.projectionMorphism (F.obj K) P ≫ G.map (Functor.LaxMonoidal.μ F K P)) ≫
        adj.counit.app (F.obj (K ⊗ P)) =
      Functor.OplaxMonoidal.δ F (G.obj (F.obj K)) P ≫ adj.counit.app (F.obj K) ▷ F.obj P ≫
        Functor.LaxMonoidal.μ F K P := by
  rw [Functor.map_comp, Category.assoc]
  erw [adj.counit_naturality]
  rw [← Category.assoc, map_projectionMorphism_comp_counit, Category.assoc]

/-- The projection morphism at `(F K, P)` followed by `G` of the tensorator of `F` is natural
in `K`. -/
theorem projectionMorphism_map_μ_natural_left {K K' : 𝒟} (f : K ⟶ K') (P : 𝒟) :
    G.map (F.map f) ▷ P ≫ adj.projectionMorphism (F.obj K') P ≫
        G.map (Functor.LaxMonoidal.μ F K' P) =
      (adj.projectionMorphism (F.obj K) P ≫ G.map (Functor.LaxMonoidal.μ F K P)) ≫
        G.map (F.map (f ▷ P)) := by
  rw [Adjunction.projectionMorphism_natural_left_assoc, ← Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_left, Functor.map_comp, Category.assoc]

/-- The projection morphism at `(F K, P)` followed by `G` of the tensorator of `F` is natural
in `P`. -/
theorem projectionMorphism_map_μ_natural_right (K : 𝒟) {P P' : 𝒟} (g : P ⟶ P') :
    G.obj (F.obj K) ◁ g ≫ adj.projectionMorphism (F.obj K) P' ≫
        G.map (Functor.LaxMonoidal.μ F K P') =
      (adj.projectionMorphism (F.obj K) P ≫ G.map (Functor.LaxMonoidal.μ F K P)) ≫
        G.map (F.map (K ◁ g)) := by
  rw [Adjunction.projectionMorphism_natural_right_assoc, ← Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_right, Functor.map_comp, Category.assoc]

end Projection

section Pasting

variable {𝒞 : Type*} [Category* 𝒞]

/-- Two families of morphisms between bifunctors, natural in each variable, agree if they agree on
the images of two essentially surjective functors. -/
theorem eq_of_naturality₂ {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁]
    [Category* D₂] (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) [L₁.EssSurj] [L₂.EssSurj]
    {S T : D₁ ⥤ D₂ ⥤ 𝒞} (φ ψ : ∀ X Y, (S.obj X).obj Y ⟶ (T.obj X).obj Y)
    (hφ₁ : ∀ {X X' : D₁} (f : X ⟶ X') (Y : D₂),
      (S.map f).app Y ≫ φ X' Y = φ X Y ≫ (T.map f).app Y)
    (hφ₂ : ∀ (X : D₁) {Y Y' : D₂} (g : Y ⟶ Y'),
      (S.obj X).map g ≫ φ X Y' = φ X Y ≫ (T.obj X).map g)
    (hψ₁ : ∀ {X X' : D₁} (f : X ⟶ X') (Y : D₂),
      (S.map f).app Y ≫ ψ X' Y = ψ X Y ≫ (T.map f).app Y)
    (hψ₂ : ∀ (X : D₁) {Y Y' : D₂} (g : Y ⟶ Y'),
      (S.obj X).map g ≫ ψ X Y' = ψ X Y ≫ (T.obj X).map g)
    (h : ∀ c₁ c₂, φ (L₁.obj c₁) (L₂.obj c₂) = ψ (L₁.obj c₁) (L₂.obj c₂)) (X : D₁) (Y : D₂) :
    φ X Y = ψ X Y := by
  have h₂ : ∀ c₁ (Y : D₂), φ (L₁.obj c₁) Y = ψ (L₁.obj c₁) Y := by
    intro c₁ Y
    refine (cancel_epi ((S.obj (L₁.obj c₁)).map (L₂.objObjPreimageIso Y).hom)).1 ?_
    rw [hφ₂, hψ₂, h]
  refine (cancel_epi ((S.map (L₁.objObjPreimageIso X).hom).app Y)).1 ?_
  rw [hφ₁, hψ₁, h₂]

theorem sideL_aux {𝒟 : Type*} [Category* 𝒟] (F : 𝒟 ⥤ 𝒞) {X₀ X₁ X₂ X₃ X₄ : 𝒟}
    {Y Z₃ W₁ W₂ W₃ W₄ W₅ W₆ W₇ : 𝒞} {m₁ : X₀ ⟶ X₁} {m₂ : X₁ ⟶ X₂} {m₃ : X₂ ⟶ X₃}
    {m₄ : X₃ ⟶ X₄} {ε₁ : F.obj X₄ ⟶ Y} {ε₀ : F.obj X₃ ⟶ Z₃} {k : Z₃ ⟶ Y}
    {aR : F.obj X₂ ⟶ W₁} {qε : W₁ ⟶ Z₃} {aRP : F.obj X₁ ⟶ W₂} {qjg : W₂ ⟶ W₁}
    {qδ : W₂ ⟶ W₃} {qεw : W₃ ⟶ W₄} {qμ : W₄ ⟶ Z₃} {δL : F.obj X₀ ⟶ W₅} {tα : W₅ ⟶ W₆}
    {μQ' : W₆ ⟶ W₃} {qεL : W₆ ⟶ W₇} {μQ'' : W₇ ⟶ W₄}
    (h₁ : F.map m₄ ≫ ε₁ = ε₀ ≫ k) (h₂ : F.map m₃ ≫ ε₀ = aR ≫ qε)
    (h₃ : F.map m₂ ≫ aR = aRP ≫ qjg) (h₄ : qjg ≫ qε = qδ ≫ qεw ≫ qμ)
    (h₅ : F.map m₁ ≫ aRP ≫ qδ = δL ≫ tα ≫ μQ') (h₆ : μQ' ≫ qεw = qεL ≫ μQ'') :
    F.map (m₁ ≫ m₂ ≫ m₃ ≫ m₄) ≫ ε₁ = δL ≫ tα ≫ qεL ≫ μQ'' ≫ qμ ≫ k := by
  simp only [Functor.map_comp, Category.assoc]
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅, reassoc_of% h₆]

theorem δ_aux {X₀ X₁ X₂ X₃ X₄ X₅ : 𝒞} {t : X₀ ⟶ X₁} {μQ : X₁ ⟶ X₂} {q : X₂ ⟶ X₃}
    {μL : X₀ ⟶ X₄} {ℓ : X₄ ⟶ X₅} {c : X₅ ⟶ X₃} {δL : X₄ ⟶ X₀} {q' : X₃ ⟶ X₂}
    (hμ : t ≫ μQ ≫ q = μL ≫ ℓ ≫ c) (hδμ : δL ≫ μL = 𝟙 _) (hqq : q ≫ q' = 𝟙 _) :
    ℓ ≫ c ≫ q' = δL ≫ t ≫ μQ := by
  calc ℓ ≫ c ≫ q' = (δL ≫ μL) ≫ ℓ ≫ c ≫ q' := by rw [hδμ, Category.id_comp]
    _ = δL ≫ t ≫ μQ ≫ q ≫ q' := by rw [Category.assoc, ← reassoc_of% hμ]
    _ = δL ≫ t ≫ μQ := by rw [hqq, Category.comp_id]

theorem inv_naturality_aux {X Y X' Y' : 𝒞} {a : X ⟶ Y} {b : X' ⟶ Y'} (e : X ≅ X') (e' : Y ≅ Y')
    (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- Naturality in the first variable of a natural transformation of bifunctors, after applying a
functor to its components. -/
theorem map_app_app_naturality_left {D₁ D₂ E : Type*} [Category* D₁] [Category* D₂]
    [Category* E] {S T : D₁ ⥤ D₂ ⥤ E} (d : S ⟶ T) (pr : E ⥤ 𝒞) {X X' : D₁} (f : X ⟶ X')
    (Y : D₂) :
    pr.map ((S.map f).app Y) ≫ pr.map ((d.app X').app Y) =
      pr.map ((d.app X).app Y) ≫ pr.map ((T.map f).app Y) := by
  rw [← pr.map_comp, ← pr.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, d.naturality]

/-- Naturality in the second variable of a natural transformation of bifunctors, after applying a
functor to its components. -/
theorem map_app_app_naturality_right {D₁ D₂ E : Type*} [Category* D₁] [Category* D₂]
    [Category* E] {S T : D₁ ⥤ D₂ ⥤ E} (d : S ⟶ T) (pr : E ⥤ 𝒞) (X : D₁) {Y Y' : D₂}
    (g : Y ⟶ Y') :
    pr.map ((S.obj X).map g) ≫ pr.map ((d.app X).app Y') =
      pr.map ((d.app X).app Y) ≫ pr.map ((T.obj X).map g) := by
  rw [← pr.map_comp, ← pr.map_comp, (d.app X).naturality g]

variable [MonoidalCategory 𝒞]

section Tensorator

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] (L : 𝒟 ⥤ 𝒞) [L.LaxMonoidal]

theorem whiskerRight_μ_natural_left {A A' : 𝒞} {X X' : 𝒟} (Y : 𝒟) {a : A ⟶ A'}
    {π : A ⟶ L.obj X} {π' : A' ⟶ L.obj X'} {h : X ⟶ X'} (hπ : a ≫ π' = π ≫ L.map h) :
    a ▷ L.obj Y ≫ π' ▷ L.obj Y ≫ Functor.LaxMonoidal.μ L X' Y =
      (π ▷ L.obj Y ≫ Functor.LaxMonoidal.μ L X Y) ≫ L.map (h ▷ Y) := by
  rw [← comp_whiskerRight_assoc, hπ, comp_whiskerRight_assoc,
    Functor.LaxMonoidal.μ_natural_left, Category.assoc]

theorem whiskerRight_μ_map_natural_left {A A' : 𝒞} {X X' Z Z' : 𝒟} (Y : 𝒟) {a : A ⟶ A'}
    {π : A ⟶ L.obj X} {π' : A' ⟶ L.obj X'} {h : X ⟶ X'} {m : X ⊗ Y ⟶ Z} {m' : X' ⊗ Y ⟶ Z'}
    {k : Z ⟶ Z'} (hπ : a ≫ π' = π ≫ L.map h) (hm : h ▷ Y ≫ m' = m ≫ k) :
    a ▷ L.obj Y ≫ π' ▷ L.obj Y ≫ Functor.LaxMonoidal.μ L X' Y ≫ L.map m' =
      (π ▷ L.obj Y ≫ Functor.LaxMonoidal.μ L X Y ≫ L.map m) ≫ L.map k := by
  rw [← comp_whiskerRight_assoc, hπ, comp_whiskerRight_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← L.map_comp, hm, L.map_comp]
  simp only [Category.assoc]

theorem whiskerLeft_μ_natural_right {A : 𝒞} {X Y Y' : 𝒟} (π : A ⟶ L.obj X) (g : Y ⟶ Y') :
    A ◁ L.map g ≫ π ▷ L.obj Y' ≫ Functor.LaxMonoidal.μ L X Y' =
      (π ▷ L.obj Y ≫ Functor.LaxMonoidal.μ L X Y) ≫ L.map (X ◁ g) := by
  rw [whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc]

theorem whiskerLeft_μ_map_natural_right {A : 𝒞} {X Y Y' Z Z' : 𝒟} (π : A ⟶ L.obj X)
    (g : Y ⟶ Y') {m : X ⊗ Y ⟶ Z} {m' : X ⊗ Y' ⟶ Z'} {k : Z ⟶ Z'}
    (hm : X ◁ g ≫ m' = m ≫ k) :
    A ◁ L.map g ≫ π ▷ L.obj Y' ≫ Functor.LaxMonoidal.μ L X Y' ≫ L.map m' =
      (π ▷ L.obj Y ≫ Functor.LaxMonoidal.μ L X Y ≫ L.map m) ≫ L.map k := by
  rw [whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_right_assoc, ← L.map_comp, hm,
    L.map_comp]
  simp only [Category.assoc]

end Tensorator

theorem sideR_aux {𝒟 : Type*} [Category* 𝒟] (F : 𝒟 ⥤ 𝒞) {X₀ X₁ X₂ X₃ X₄ : 𝒟}
    {Y E₃ RK K' L S T₁ T₂ P₂ Z' W₇ : 𝒞} {w : X₀ ⟶ X₁} {pm : X₁ ⟶ X₂} {n₁ : X₂ ⟶ X₃}
    {n₂ : X₃ ⟶ X₄} {ε₁ : F.obj X₄ ⟶ Y} {ε₂ : F.obj X₂ ⟶ K' ⊗ L} {ε₃ : F.obj X₃ ⟶ E₃}
    {h₁' : K' ⊗ L ⟶ E₃} {h₂' : E₃ ⟶ Y} {δ' : F.obj X₁ ⟶ RK ⊗ L} {εK : RK ⟶ K'}
    {δL : F.obj X₀ ⟶ S ⊗ L} {xx : S ⟶ RK} {aR : S ⟶ T₁} {qε : T₁ ⟶ T₂} {aKinv : T₂ ⟶ K'}
    {aK : K' ⟶ T₂} {aP : L ⟶ P₂} {aKP : Y ⟶ Z'} {aKPinv : Z' ⟶ Y} {μQ'' : T₂ ⊗ P₂ ⟶ W₇}
    {qμ : W₇ ⟶ Z'}
    (hn₂ : F.map n₂ ≫ ε₁ = ε₃ ≫ h₂') (hn₁ : F.map n₁ ≫ ε₃ = ε₂ ≫ h₁')
    (hpm : F.map pm ≫ ε₂ = δ' ≫ εK ▷ L) (hδ : F.map w ≫ δ' = δL ≫ xx ▷ L)
    (hx : xx ≫ εK = aR ≫ qε ≫ aKinv) (hH : h₁' ≫ h₂' ≫ aKP = (aK ⊗ₘ aP) ≫ μQ'' ≫ qμ)
    (hinvK : aKinv ≫ aK = 𝟙 _) (hinvKP : aKP ≫ aKPinv = 𝟙 _) :
    F.map (w ≫ pm ≫ n₁ ≫ n₂) ≫ ε₁ =
      δL ≫ (aR ⊗ₘ aP) ≫ qε ▷ P₂ ≫ μQ'' ≫ qμ ≫ aKPinv := by
  have e₁ : F.map n₁ ≫ F.map n₂ ≫ ε₁ = ε₂ ≫ h₁' ≫ h₂' := by rw [hn₂, reassoc_of% hn₁]
  have e₂ : h₁' ≫ h₂' = (aK ⊗ₘ aP) ≫ μQ'' ≫ qμ ≫ aKPinv := by
    calc h₁' ≫ h₂' = h₁' ≫ h₂' ≫ aKP ≫ aKPinv := by rw [hinvKP, Category.comp_id]
      _ = (aK ⊗ₘ aP) ≫ μQ'' ≫ qμ ≫ aKPinv := by rw [reassoc_of% hH]
  have e₀ : aKinv ▷ L ≫ aK ▷ L = 𝟙 _ := by
    rw [← comp_whiskerRight, hinvK, id_whiskerRight]
  have e₃ : (aR ≫ qε ≫ aKinv) ▷ L ≫ (aK ⊗ₘ aP) = (aR ⊗ₘ aP) ≫ qε ▷ P₂ := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, comp_whiskerRight,
      comp_whiskerRight, Category.assoc, Category.assoc, reassoc_of% e₀, Category.assoc,
      whisker_exchange]
  simp only [Functor.map_comp, Category.assoc]
  rw [e₁, reassoc_of% hpm, reassoc_of% hδ, ← comp_whiskerRight_assoc, hx, e₂, reassoc_of% e₃]

theorem whisker_aux {A A' B B' M₁ M₂ N₁ N₂ : 𝒞} (a : A ≅ A') (b : B ⟶ B')
    {m₁ : A' ⊗ B' ⟶ M₁} {m₂ : M₁ ⟶ M₂} {n₁ : A ⊗ B ⟶ N₁} {n₂ : N₁ ⟶ N₂} (c : N₂ ≅ M₂)
    (h : (a.hom ⊗ₘ b) ≫ m₁ ≫ m₂ = n₁ ≫ n₂ ≫ c.hom) :
    A' ◁ b ≫ m₁ ≫ m₂ ≫ c.inv = a.inv ▷ B ≫ n₁ ≫ n₂ := by
  have e : A' ◁ b = a.inv ▷ B ≫ (a.hom ⊗ₘ b) := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [e, Category.assoc, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

theorem hom₁_aux {X₁ LI QI LP QP M N U V LT LIP : 𝒞} {fac : X₁ ⟶ QI} {π : X₁ ⟶ LI}
    {aI : LI ⟶ QI} {aP : LP ⟶ QP} {μQ : QI ⊗ QP ⟶ M} {a : M ⟶ N} {cu : N ⟶ U} {dm : U ⟶ V}
    {π' : U ⟶ LIP} {π'' : V ⟶ LT} {aIP : LIP ⟶ N} {aIP' : N ⟶ LIP} {μL : LI ⊗ LP ⟶ LT}
    {ℓ : LT ⟶ LIP} {ℓ' : LIP ⟶ LT}
    (hfac : fac = π ≫ aI) (hcu : cu ≫ π' = aIP') (hdm : dm ≫ π'' = π' ≫ ℓ')
    (hH : (aI ⊗ₘ aP) ≫ μQ ≫ a = μL ≫ ℓ ≫ aIP) (hinv₁ : aIP ≫ aIP' = 𝟙 _)
    (hinv₂ : ℓ ≫ ℓ' = 𝟙 _) :
    (X₁ ◁ aP ≫ fac ▷ QP ≫ (μQ ≫ a ≫ cu) ≫ dm) ≫ π'' = π ▷ LP ≫ μL := by
  subst hfac
  have e : X₁ ◁ aP ≫ (π ≫ aI) ▷ QP = π ▷ LP ≫ (aI ⊗ₘ aP) := by
    rw [comp_whiskerRight, whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc, hdm]
  rw [reassoc_of% hcu, reassoc_of% e, reassoc_of% hH, reassoc_of% hinv₁, hinv₂, Category.comp_id]

theorem hom₂_aux {X₂ QG LRI LP QP M N U V A B C' : 𝒞} {fac : X₂ ⟶ QG} {nI : QG ⟶ LRI}
    {π : X₂ ⟶ LRI} {aP : LP ⟶ QP} {μQ : QG ⊗ QP ⟶ M} {b : M ⟶ N} {cu : N ⟶ U}
    {π' : U ⟶ C'} {nIP : N ⟶ C'} {dm : U ⟶ V} {π'' : V ⟶ B} {ℓ' : C' ⟶ B}
    {μL : LRI ⊗ LP ⟶ A} {y : A ⟶ B} {ℓ : B ⟶ C'}
    (hfac : fac ≫ nI = π) (hcu : cu ≫ π' = nIP) (hdm : dm ≫ π'' = π' ≫ ℓ')
    (hcore : QG ◁ aP ≫ μQ ≫ b ≫ nIP = nI ▷ LP ≫ μL ≫ y ≫ ℓ) (hinv : ℓ ≫ ℓ' = 𝟙 _) :
    (X₂ ◁ aP ≫ fac ▷ QP ≫ (μQ ≫ b ≫ cu) ≫ dm) ≫ π'' = π ▷ LP ≫ μL ≫ y := by
  subst hfac
  simp only [Category.assoc, hdm, comp_whiskerRight]
  rw [reassoc_of% hcu, whisker_exchange_assoc, reassoc_of% hcore, hinv, Category.comp_id]

theorem c2_aux {𝒞₀ 𝒟 : Type*} [Category* 𝒞₀] [Category* 𝒟]
    (F : 𝒞₀ ⥤ 𝒞) (Li : 𝒟 ⥤ 𝒞) {QG LP QP : 𝒞} {M₀ M₁ M₂ : 𝒞₀}
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ X₀ X₀' W₀ W₁ W₂ : 𝒟} {aiP : LP ⟶ QP} {μQs : QG ⊗ QP ⟶ F.obj M₀}
    {b₁ : M₀ ⟶ M₁} {b₂ : M₁ ⟶ M₂} {kinv : F.obj M₂ ⟶ Li.obj Y₀} {u : Y₀ ⟶ Y₁} {v : Y₁ ⟶ Y₂}
    {aKinv : QG ⟶ Li.obj Z₀} {uK : Z₀ ⟶ Z₁} {vK : Z₁ ⟶ Z₂} {μL : Li.obj Z₂ ⊗ LP ⟶ Li.obj W₀}
    {μL₀ : Li.obj Z₀ ⊗ LP ⟶ Li.obj X₀'} {w : X₀' ⟶ W₀} {p₁ : W₀ ⟶ W₁} {p₂ : W₁ ⟶ W₂}
    {s : W₂ ⟶ Y₂} {kinv' : F.obj M₁ ⟶ Li.obj X₀} {gQ : X₀ ⟶ Y₀} {mQ : X₀' ⟶ X₀}
    (hA : F.map b₂ ≫ kinv = kinv' ≫ Li.map gQ)
    (hB : QG ◁ aiP ≫ μQs ≫ F.map b₁ ≫ kinv' = aKinv ▷ LP ≫ μL₀ ≫ Li.map mQ)
    (hμnat : (Li.map uK ≫ Li.map vK) ▷ LP ≫ μL = μL₀ ≫ Li.map w)
    (hstar : mQ ≫ gQ ≫ u ≫ v = w ≫ p₁ ≫ p₂ ≫ s) :
    QG ◁ aiP ≫ μQs ≫ F.map (b₁ ≫ b₂) ≫ kinv ≫ Li.map u ≫ Li.map v =
      (aKinv ≫ Li.map uK ≫ Li.map vK) ▷ LP ≫ μL ≫ Li.map (p₁ ≫ p₂) ≫ Li.map s := by
  have hs := congrArg Li.map hstar
  simp only [Functor.map_comp, Category.assoc] at hs ⊢
  rw [reassoc_of% hA, reassoc_of% hB, comp_whiskerRight, Category.assoc, reassoc_of% hμnat, hs]

end Pasting

section CounitOnComplexes

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [Abelian.HasKInjectiveResolutions D]
  {P : C ⥤ D} {R : D ⥤ C} [P.Additive] [R.Additive] (adj : P ⊣ R)
  {LP : DerivedCategory C ⥤ DerivedCategory D}
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : LP ⊣ R.rightDerivedFunctor)

private theorem counitQ_aux {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : 𝒞}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {s : X₂ ⟶ X₃} {c : X₁ ⟶ X₄} {d : X₄ ⟶ X₃} {f : X₀ ⟶ X₅}
    {g : X₅ ⟶ X₄} {h : X₅ ⟶ X₆}
    {k : X₆ ⟶ X₃} {h' : X₀ ⟶ X₇} {m : X₇ ⟶ X₆} {n : X₇ ⟶ X₂}
    (e₁ : b ≫ s = c ≫ d) (e₂ : a ≫ c = f ≫ g) (e₃ : g ≫ d = h ≫ k) (e₄ : f ≫ h = h' ≫ m)
    (e₅ : m ≫ k = n ≫ s) : (a ≫ b) ≫ s = (h' ≫ n) ≫ s := by
  rw [Category.assoc, e₁, reassoc_of% e₂, e₃, reassoc_of% e₄, e₅, Category.assoc]

/-- **The derived counit on complexes.** If the counit of `adj' : LP ⊣ R(R)` is compatible with
the counit of `adj : P ⊣ R` on the homotopy category, then for every complex `B` the image under
`LP` of the computation unit `Q (R B) ⟶ R(R) (Q B)` followed by the counit of `adj'` is the
isomorphism `LP (Q (R B)) ≅ Q (P (R B))` followed by the image of the counit of `adj` on
complexes. -/
theorem counit_app_Q_unitQ
    (hε : ∀ Y : HomotopyCategory D (ComplexShape.up ℤ),
      LP.map (R.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
        α.hom.app ((R.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))
    (B : CochainComplex D ℤ) :
    LP.map (R.rightDerivedFunctorUnitQ B) ≫ adj'.counit.app (Q.obj B) =
      (DerivedCone.objQIso P LP α ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj B)).hom ≫
        Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app B) := by
  obtain ⟨I, _, s, _, hs⟩ := Abelian.HasKInjectiveResolutions.exists_isKInjective B
  have : IsIso (Q.map s) := (isIso_Q_map_iff_quasiIso (φ := s)).2 hs
  refine (cancel_mono (Q.map s)).1 ?_
  have e₁ := (adj'.counit.naturality (Q.map s)).symm
  have e₂ := (LP.map_comp _ _).symm.trans ((congrArg LP.map
    (R.rightDerivedFunctorUnitQ_naturality s).symm).trans (LP.map_comp _ _))
  have e₃ := (congrArg (fun x => LP.map x ≫ adj'.counit.app (Q.obj I))
    (R.rightDerivedFunctorUnitQ_eq I)).trans (DerivedCone.counit_app_Q adj α adj' hε I)
  have e₄ := DerivedCone.objQIso_hom_naturality P LP α
    ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map s)
  have e₅ := (Q.map_comp _ _).symm.trans ((congrArg Q.map
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.naturality s)).trans (Q.map_comp _ _))
  exact counitQ_aux e₁ e₂ e₃ e₄ e₅

end CounitOnComplexes

section Components

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_components_C : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_components_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  [Abelian.HasFunctorialFlatResolution D] {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G}
  (t : ChainTensorData τ)

theorem chainConeTensorHom_hom₁ (K P : CochainComplex C ℤ) :
    (chainConeTensorHom t K P).hom₁ =
      Functor.LaxMonoidal.μ Q ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        Q.map (t.a K P) ≫ (coneUnitApp τ (K ⊗ P)).hom₁ := by
  have h := tensorMappingConeTriangleHom_hom₁
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ((F.mapHomologicalComplex (.up ℤ)).obj P)
  exact congrArg (fun x => x ≫ Q.map (t.a K P) ≫ (coneUnitApp τ (K ⊗ P)).hom₁) h

theorem chainConeTensorHom_hom₂ (K P : CochainComplex C ℤ) :
    (chainConeTensorHom t K P).hom₂ =
      Functor.LaxMonoidal.μ Q ((G.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        Q.map (t.b K P) ≫ (coneUnitApp τ (K ⊗ P)).hom₂ := by
  have h := tensorMappingConeTriangleHom_hom₂
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ((F.mapHomologicalComplex (.up ℤ)).obj P)
  exact congrArg (fun x => x ≫ Q.map (t.b K P) ≫ (coneUnitApp τ (K ⊗ P)).hom₂) h

variable [Abelian.HasFunctorialFlatResolution C] (Λ : DerivedCategory C ⥤ DerivedCategory D)
  (e : CochainComplex.ιKFlat C ⋙ Q ⋙ Λ ≅
    CochainComplex.ιKFlat C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ Q)

theorem dChainApp_hom₁ (I : CochainComplex.KInjectives C) (P : CochainComplex.KFlat C) :
    (dChainApp t Λ e I P).hom₁ =
      ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)).obj₁ ◁ eApp Λ e P ≫
        (facApp τ I).hom₁ ▷ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) ≫
        (Functor.LaxMonoidal.μ Q ((F.mapHomologicalComplex (.up ℤ)).obj I.obj)
            ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) ≫
          Q.map (t.a I.obj P.obj) ≫ (coneUnitApp τ (I.obj ⊗ P.obj)).hom₁) ≫
        ((DerivedCone.derivedConeTriangle τ).map (μIsoKFlat I.obj P).inv).hom₁ := by
  have h := chainConeTensorHom_hom₁ t I.obj P.obj
  change _ ≫ _ ≫ (chainConeTensorHom t I.obj P.obj).hom₁ ≫ _ = _
  rw [h]
  rfl

theorem dChainApp_hom₂ (I : CochainComplex.KInjectives C) (P : CochainComplex.KFlat C) :
    (dChainApp t Λ e I P).hom₂ =
      ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)).obj₂ ◁ eApp Λ e P ≫
        (facApp τ I).hom₂ ▷ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) ≫
        (Functor.LaxMonoidal.μ Q ((G.mapHomologicalComplex (.up ℤ)).obj I.obj)
            ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) ≫
          Q.map (t.b I.obj P.obj) ≫ (coneUnitApp τ (I.obj ⊗ P.obj)).hom₂) ≫
        ((DerivedCone.derivedConeTriangle τ).map (μIsoKFlat I.obj P).inv).hom₂ := by
  have h := chainConeTensorHom_hom₂ t I.obj P.obj
  change _ ≫ _ ≫ (chainConeTensorHom t I.obj P.obj).hom₂ ≫ _ = _
  rw [h]
  rfl

end Components

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{v} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalClosed 𝒜] [BraidedCategory 𝒜]
  {𝒢 : Type u'} [Category.{v'} 𝒢] [Abelian 𝒢] [IsGrothendieckAbelian.{v'} 𝒢]
  [MonoidalCategory 𝒢] [MonoidalPreadditive 𝒢] [MonoidalClosed 𝒢] [BraidedCategory 𝒢]
  {𝒮 : Type u''} [Category.{v''} 𝒮] [Abelian 𝒮] [IsGrothendieckAbelian.{v''} 𝒮]
  [MonoidalCategory 𝒮] [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]

local instance hasColimitsOfSize_unitConeTensor_𝒜 : HasColimitsOfSize.{0, 0} 𝒜 :=
  hasColimitsOfSizeShrink 𝒜

local instance hasColimitsOfSize_unitConeTensor_𝒢 : HasColimitsOfSize.{0, 0} 𝒢 :=
  hasColimitsOfSizeShrink 𝒢

local instance hasColimitsOfSize_unitConeTensor_𝒮 : HasColimitsOfSize.{0, 0} 𝒮 :=
  hasColimitsOfSizeShrink 𝒮

variable {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r)
  [(i.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal]

section Chain

omit [IsGrothendieckAbelian.{v} 𝒜] [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜]
  [MonoidalClosed 𝒜] [BraidedCategory 𝒜] [IsGrothendieckAbelian.{v'} 𝒢] [MonoidalCategory 𝒢]
  [MonoidalPreadditive 𝒢] [MonoidalClosed 𝒢] [BraidedCategory 𝒢] [IsGrothendieckAbelian.{v''} 𝒮]
  [MonoidalCategory 𝒮] [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]
  [(i.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal] in
theorem mapHomologicalComplex_whiskeredUnit_app (K : CochainComplex 𝒜 ℤ) :
    (NatTrans.mapHomologicalComplex (DerivedCone.whiskeredUnit i adj) (ComplexShape.up ℤ)).app
        K =
      (i.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) := rfl

/-- The chain-level comparison `i r j K ⊗ i P ⟶ i r j (K ⊗ P)`: the tensorator of `i` on complexes,
followed by `i` of the projection morphism of `j ⊣ r` on complexes and of `r` of the tensorator of
`j`. -/
def unitChainB (K P : CochainComplex 𝒜 ℤ) :
    (((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⊗
        (i.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      (((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K ⊗ P) :=
  Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ))
      ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) P ≫
    (i.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) P ≫
        (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) K P))

theorem unitChainB_comm (K P : CochainComplex 𝒜 ℤ) :
    ((NatTrans.mapHomologicalComplex (DerivedCone.whiskeredUnit i adj) (ComplexShape.up ℤ)).app
        K ▷ (i.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫ unitChainB adj K P =
      Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) K P ≫
        (NatTrans.mapHomologicalComplex (DerivedCone.whiskeredUnit i adj)
          (ComplexShape.up ℤ)).app (K ⊗ P) := by
  have h := Functor.LaxMonoidal.μ_natural_left (i.mapHomologicalComplex (ComplexShape.up ℤ))
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) P
  rw [mapHomologicalComplex_whiskeredUnit_app, mapHomologicalComplex_whiskeredUnit_app,
    unitChainB]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (((i.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _).symm.trans
        (congrArg (i.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (unit_whiskerRight_projectionMorphism_map_μ
            (adj.mapHomologicalComplex (ComplexShape.up ℤ)) K P)))))

theorem unitChainB_natural_left {K K' : CochainComplex 𝒜 ℤ} (f : K ⟶ K')
    (P : CochainComplex 𝒜 ℤ) :
    ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).map f ▷
        (i.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫ unitChainB adj K' P =
      unitChainB adj K P ≫
        (((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).map (f ▷ P) := by
  have h₁ := Functor.LaxMonoidal.μ_natural_left (i.mapHomologicalComplex (ComplexShape.up ℤ))
    ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) P
  have h₂ := projectionMorphism_map_μ_natural_left
    (adj.mapHomologicalComplex (ComplexShape.up ℤ)) f P
  have h₃ := (Functor.map_comp (i.mapHomologicalComplex (ComplexShape.up ℤ)) _ _).symm.trans
    ((congrArg (i.mapHomologicalComplex (ComplexShape.up ℤ)).map h₂).trans
      (Functor.map_comp _ _ _))
  have key := DerivedCone.paste₂ h₁ h₃
  rw [unitChainB, unitChainB]
  exact key

theorem unitChainB_natural_right (K : CochainComplex 𝒜 ℤ) {P P' : CochainComplex 𝒜 ℤ}
    (g : P ⟶ P') :
    ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ◁
        (i.mapHomologicalComplex (ComplexShape.up ℤ)).map g) ≫ unitChainB adj K P' =
      unitChainB adj K P ≫
        (((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).map (K ◁ g) := by
  have h₁ := Functor.LaxMonoidal.μ_natural_right (i.mapHomologicalComplex (ComplexShape.up ℤ))
    ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) g
  have h₂ := projectionMorphism_map_μ_natural_right
    (adj.mapHomologicalComplex (ComplexShape.up ℤ)) K g
  have h₃ := (Functor.map_comp (i.mapHomologicalComplex (ComplexShape.up ℤ)) _ _).symm.trans
    ((congrArg (i.mapHomologicalComplex (ComplexShape.up ℤ)).map h₂).trans
      (Functor.map_comp _ _ _))
  have key := DerivedCone.paste₂ h₁ h₃
  rw [unitChainB, unitChainB]
  exact key

/-- The chain-level tensor data of the whiskered unit `i ⟶ (j ⋙ r) ⋙ i` of `j ⊣ r`, from the
monoidal structures of `i` and `j` on complexes and the projection morphism of `j ⊣ r` on
complexes. -/
def unitChainTensorData : ChainTensorData (DerivedCone.whiskeredUnit i adj) where
  a K P := Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) K P
  b K P := unitChainB adj K P
  comm K P := unitChainB_comm adj K P
  a_natural_left f P := Functor.LaxMonoidal.μ_natural_left _ f P
  a_natural_right K _ _ g := Functor.LaxMonoidal.μ_natural_right _ K g
  b_natural_left f P := unitChainB_natural_left adj f P
  b_natural_right K _ _ g := unitChainB_natural_right adj K g

end Chain

section Derived

variable [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w'} 𝒢] [HasDerivedCategory.{w''} 𝒮]
  [Abelian.HasFunctorialFlatResolution 𝒜] [Abelian.HasFunctorialFlatResolution 𝒢]
  [Abelian.HasFunctorialFlatResolution 𝒮]
  {Li : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (αi : DerivedCategory.Qh ⋙ Li ≅
    i.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lj : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒢}
  (αj : DerivedCategory.Qh ⋙ Lj ≅
    j.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : Lj ⊣ r.rightDerivedFunctor)

/-- The tensor comparison `T(X) ⊗ Li(Y) ⟶ T(X ⊗ Y)` for the derived cone triangles `T` of the
whiskered unit `i ⟶ (j ⋙ r) ⋙ i`, induced by the chain-level data `unitChainTensorData`. -/
def unitConeTensorHom :
    sourceBifunctor (DerivedCone.whiskeredUnit i adj) Li ⟶
      targetBifunctor (DerivedCone.whiskeredUnit i adj) :=
  derivedConeTensorHom (unitChainTensorData adj) Li
    (Functor.isoWhiskerLeft (CochainComplex.ιKFlat 𝒜) (DerivedCone.objQNatIso i Li αi))

section Monoidal

variable [Lj.Monoidal]

/-- The key identity in the derived category of `𝒜` behind the second component of
`unitConeTensorHom`: on complexes `K` and `P`, the chain-level projection morphism of `j ⊣ r`
followed by the computation unit of `R(r)` agrees with the computation unit at `K` tensored with
`Q P` followed by the projection morphism of `Lj ⊣ R(r)` and by the tensorators of `Lj` and `Q`. -/
theorem unitCone_star
    (hj : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso j Lj αj A).hom ⊗ₘ (DerivedCone.objQIso j Lj αj B).hom) ≫
          Functor.LaxMonoidal.μ Q ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Lj (Q.obj A) (Q.obj B) ≫ Lj.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso j Lj αj (A ⊗ B)).hom)
    (hε : ∀ Y : HomotopyCategory 𝒢 (ComplexShape.up ℤ),
      Lj.map (r.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
        αj.hom.app ((r.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))
    (K P : CochainComplex 𝒜 ℤ) :
    Functor.LaxMonoidal.μ Q ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) P ≫
        Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) P ≫
          (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) K P)) ≫
        r.rightDerivedFunctorUnitQ ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K ⊗ P)) ≫
        r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj (K ⊗ P)).inv =
      (r.rightDerivedFunctorUnitQ ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
          r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj K).inv) ▷ Q.obj P ≫
        adj'.projectionMorphism (Lj.obj (Q.obj K)) (Q.obj P) ≫
        r.rightDerivedFunctor.map (Functor.LaxMonoidal.μ Lj (Q.obj K) (Q.obj P)) ≫
        r.rightDerivedFunctor.map (Lj.map (Functor.LaxMonoidal.μ Q K P)) := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have h₁ : Lj.map (r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj (K ⊗ P)).inv) ≫
        adj'.counit.app (Lj.obj (Q.obj (K ⊗ P))) =
      adj'.counit.app (Q.obj ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K ⊗ P))) ≫
        (DerivedCone.objQIso j Lj αj (K ⊗ P)).inv :=
    adj'.counit_naturality _
  have h₂ := counit_app_Q_unitQ adj αj adj' hε
    ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K ⊗ P))
  have h₃ := DerivedCone.objQIso_hom_naturality j Lj αj
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) P ≫
      (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) K P))
  have h₄ := (Q.map_comp _ _).symm.trans ((congrArg Q.map
    (map_projectionMorphism_map_μ_comp_counit (adj.mapHomologicalComplex (ComplexShape.up ℤ))
      K P)).trans ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))))
  have hqq : Q.map (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ))
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) P) ≫
      Q.map (Functor.OplaxMonoidal.δ (j.mapHomologicalComplex (ComplexShape.up ℤ))
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) P) = 𝟙 _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (Functor.Monoidal.μ_δ _ _ _)).trans
      (Q.map_id _))
  have h₅ := δ_aux (hj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) P) (Functor.Monoidal.δ_μ Lj _ _) hqq
  have h₆ := (Functor.LaxMonoidal.μ_natural_left Q
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).symm
  have hn₂ : Lj.map (r.rightDerivedFunctor.map (Lj.map (Functor.LaxMonoidal.μ Q K P))) ≫
        adj'.counit.app (Lj.obj (Q.obj (K ⊗ P))) =
      adj'.counit.app (Lj.obj (Q.obj K ⊗ Q.obj P)) ≫ Lj.map (Functor.LaxMonoidal.μ Q K P) :=
    adj'.counit_naturality _
  have hn₁ : Lj.map (r.rightDerivedFunctor.map (Functor.LaxMonoidal.μ Lj (Q.obj K) (Q.obj P))) ≫
        adj'.counit.app (Lj.obj (Q.obj K ⊗ Q.obj P)) =
      adj'.counit.app (Lj.obj (Q.obj K) ⊗ Lj.obj (Q.obj P)) ≫
        Functor.LaxMonoidal.μ Lj (Q.obj K) (Q.obj P) :=
    adj'.counit_naturality _
  have hpm := map_projectionMorphism_comp_counit adj' (Lj.obj (Q.obj K)) (Q.obj P)
  have hδ := (Functor.OplaxMonoidal.δ_natural_left Lj
    (r.rightDerivedFunctorUnitQ ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj K).inv) (Q.obj P)).symm
  have hx : Lj.map (r.rightDerivedFunctorUnitQ
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj K).inv) ≫
        adj'.counit.app (Lj.obj (Q.obj K)) =
      (DerivedCone.objQIso j Lj αj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))).hom ≫
        Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (DerivedCone.objQIso j Lj αj K).inv := by
    have e := adj'.counit_naturality (DerivedCone.objQIso j Lj αj K).inv
    have e' := counit_app_Q_unitQ adj αj adj' hε
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    rw [Lj.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) e').trans (Category.assoc _ _ _)))
  exact (sideL_aux Lj h₁ h₂ h₃ h₄ h₅ h₆).trans (sideR_aux Lj hn₂ hn₁ hpm hδ hx (hj K P).symm
    (Iso.inv_hom_id _) (Iso.hom_inv_id _)).symm

variable [Li.LaxMonoidal]

/-- The identity in the derived category of `𝒮` behind the second component of
`unitConeTensorHom`: the chain-level comparison `unitChainB` followed by the computation map
`nearbyUnitOnComplexes` agrees with the computation map at `K` tensored with `Li (Q P)` followed
by the tensorator of `Li`, the projection morphism of `Lj ⊣ R(r)` and the tensorators of `Lj` and
`Q`. -/
theorem unitCone_core
    (hi : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso i Li αi A).hom ⊗ₘ (DerivedCone.objQIso i Li αi B).hom) ≫
          Functor.LaxMonoidal.μ Q ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Li (Q.obj A) (Q.obj B) ≫ Li.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso i Li αi (A ⊗ B)).hom)
    (hj : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso j Lj αj A).hom ⊗ₘ (DerivedCone.objQIso j Lj αj B).hom) ≫
          Functor.LaxMonoidal.μ Q ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Lj (Q.obj A) (Q.obj B) ≫ Lj.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso j Lj αj (A ⊗ B)).hom)
    (hε : ∀ Y : HomotopyCategory 𝒢 (ComplexShape.up ℤ),
      Lj.map (r.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
        αj.hom.app ((r.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))
    (K P : CochainComplex 𝒜 ℤ) :
    Q.obj ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ◁
          (DerivedCone.objQIso i Li αi P).hom ≫
        Functor.LaxMonoidal.μ Q ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        Q.map (unitChainB adj K P) ≫
        (DerivedCone.nearbyUnitOnComplexes (r := r) αi αj).app (K ⊗ P) =
      (DerivedCone.nearbyUnitOnComplexes (r := r) αi αj).app K ▷ Li.obj (Q.obj P) ≫
        Functor.LaxMonoidal.μ Li (r.rightDerivedFunctor.obj (Lj.obj (Q.obj K))) (Q.obj P) ≫
        Li.map (adj'.projectionMorphism (Lj.obj (Q.obj K)) (Q.obj P) ≫
          r.rightDerivedFunctor.map (Functor.LaxMonoidal.μ Lj (Q.obj K) (Q.obj P))) ≫
        Li.map (r.rightDerivedFunctor.map (Lj.map (Functor.LaxMonoidal.μ Q K P))) := by
  have hA := inv_naturality_aux _ _ (DerivedCone.objQIso_hom_naturality i Li αi
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) P ≫
      (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) K P)))
  have hB := whisker_aux (DerivedCone.objQIso i Li αi ((r.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    (DerivedCone.objQIso i Li αi P).hom
    (DerivedCone.objQIso i Li αi ((r.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⊗ P))
    (hi _ P)
  have hμnat : (Li.map (r.rightDerivedFunctorUnitQ ((j.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) ≫
        Li.map (r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj K).inv)) ▷ Li.obj (Q.obj P) ≫
      Functor.LaxMonoidal.μ Li (r.rightDerivedFunctor.obj (Lj.obj (Q.obj K))) (Q.obj P) =
      Functor.LaxMonoidal.μ Li (Q.obj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) (Q.obj P) ≫
        Li.map ((r.rightDerivedFunctorUnitQ ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
          r.rightDerivedFunctor.map (DerivedCone.objQIso j Lj αj K).inv) ▷ Q.obj P) := by
    rw [← Li.map_comp]
    exact Functor.LaxMonoidal.μ_natural_left Li _ (Q.obj P)
  have key := c2_aux Q Li hA hB hμnat (unitCone_star adj αj adj' hj hε K P)
  rw [DerivedCone.nearbyUnitOnComplexes_app, DerivedCone.nearbyUnitOnComplexes_app, unitChainB]
  exact key

omit [HasDerivedCategory.{w'} 𝒢] [Abelian.HasFunctorialFlatResolution 𝒢] in
/-- The first component of `unitConeTensorHom` at `(Q I, Q P)`, for a K-injective `I` and a K-flat
`P`, is the tensorator of `Li` under the identification `DerivedCone.unitConeπ₁Iso`. -/
theorem unitConeTensorHom_hom₁_kInjective_kFlat
    (hi : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso i Li αi A).hom ⊗ₘ (DerivedCone.objQIso i Li αi B).hom) ≫
          Functor.LaxMonoidal.μ Q ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Li (Q.obj A) (Q.obj B) ≫ Li.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso i Li αi (A ⊗ B)).hom)
    (I : CochainComplex.KInjectives 𝒜) (P : CochainComplex.KFlat 𝒜) :
    (((unitConeTensorHom adj αi).app (Q.obj I.obj)).app (Q.obj P.obj)).hom₁ ≫
        (DerivedCone.unitConeπ₁Iso adj αi).hom.app (Q.obj I.obj ⊗ Q.obj P.obj) =
      (DerivedCone.unitConeπ₁Iso adj αi).hom.app (Q.obj I.obj) ▷ Li.obj (Q.obj P.obj) ≫
        Functor.LaxMonoidal.μ Li (Q.obj I.obj) (Q.obj P.obj) := by
  have : I.obj.IsKInjective := I.property
  have hfac : (facApp (DerivedCone.whiskeredUnit i adj) I).hom₁ =
      (DerivedCone.unitConeπ₁Iso adj αi).hom.app (Q.obj I.obj) ≫
        (DerivedCone.objQIso i Li αi I.obj).hom :=
    ((Iso.eq_comp_inv _).1 (DerivedCone.unitConeπ₁Iso_hom_app adj αi I.obj)).symm
  rw [unitConeTensorHom, derivedConeTensorHom_app_app, dChainApp_hom₁]
  exact hom₁_aux hfac (DerivedCone.unitConeUnit_hom₁ adj αi (I.obj ⊗ P.obj))
    ((DerivedCone.unitConeπ₁Iso adj αi).hom.naturality (μIsoKFlat I.obj P).inv) (hi I.obj P.obj)
    (Iso.hom_inv_id _) (Li.mapIso (μIsoKFlat I.obj P)).hom_inv_id

omit [HasDerivedCategory.{w'} 𝒢] [Abelian.HasFunctorialFlatResolution 𝒢] in
/-- **First component.** Under the identification `DerivedCone.unitConeπ₁Iso` of the first vertex
of the derived cone triangle with `Li`, the first component of `unitConeTensorHom` at `(X, Y)` is
the tensorator `Li X ⊗ Li Y ⟶ Li (X ⊗ Y)`. -/
theorem unitConeTensorHom_hom₁
    (hi : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso i Li αi A).hom ⊗ₘ (DerivedCone.objQIso i Li αi B).hom) ≫
          Functor.LaxMonoidal.μ Q ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Li (Q.obj A) (Q.obj B) ≫ Li.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso i Li αi (A ⊗ B)).hom)
    (X Y : DerivedCategory 𝒜) :
    (((unitConeTensorHom adj αi).app X).app Y).hom₁ ≫
        (DerivedCone.unitConeπ₁Iso adj αi).hom.app (X ⊗ Y) =
      (DerivedCone.unitConeπ₁Iso adj αi).hom.app X ▷ Li.obj Y ≫
        Functor.LaxMonoidal.μ Li X Y := by
  have := Localization.essSurj (CochainComplex.KInjectives.ι ⋙ Q)
    (CochainComplex.KInjectives.quasiIso 𝒜)
  have : (CochainComplex.ιKFlat 𝒜 ⋙ Q).IsLocalization
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)).WKFlat :=
    inferInstanceAs (((HomologicalComplex.quasiIso 𝒜
      (ComplexShape.up ℤ)).localizerMorphismKFlat.functor ⋙ Q).IsLocalization _)
  have := Localization.essSurj (CochainComplex.ιKFlat 𝒜 ⋙ Q)
    (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)).WKFlat
  refine eq_of_naturality₂ (CochainComplex.KInjectives.ι ⋙ Q) (CochainComplex.ιKFlat 𝒜 ⋙ Q)
    (S := sourceBifunctor (DerivedCone.whiskeredUnit i adj) Li ⋙
      (Functor.whiskeringRight _ _ _).obj Triangle.π₁)
    (T := curriedTensor (DerivedCategory 𝒜) ⋙ (Functor.whiskeringRight _ _ _).obj Li)
    (fun X Y => (((unitConeTensorHom adj αi).app X).app Y).hom₁ ≫
      (DerivedCone.unitConeπ₁Iso adj αi).hom.app (X ⊗ Y))
    (fun X Y => (DerivedCone.unitConeπ₁Iso adj αi).hom.app X ▷ Li.obj Y ≫
      Functor.LaxMonoidal.μ Li X Y)
    (fun f Y => ?_) (fun X _ _ g => ?_) (fun f Y => ?_) (fun X _ _ g => ?_)
    (fun I P => unitConeTensorHom_hom₁_kInjective_kFlat adj αi hi I P) X Y
  · exact DerivedCone.paste₂
      (map_app_app_naturality_left (unitConeTensorHom adj αi) Triangle.π₁ f Y)
      ((DerivedCone.unitConeπ₁Iso adj αi).hom.naturality (f ▷ Y))
  · exact DerivedCone.paste₂
      (map_app_app_naturality_right (unitConeTensorHom adj αi) Triangle.π₁ X g)
      ((DerivedCone.unitConeπ₁Iso adj αi).hom.naturality (X ◁ g))
  · exact whiskerRight_μ_natural_left Li Y
      ((DerivedCone.unitConeπ₁Iso adj αi).hom.naturality f)
  · exact whiskerLeft_μ_natural_right Li ((DerivedCone.unitConeπ₁Iso adj αi).hom.app X) g

variable [j.PreservesKInjectiveComplexes]

/-- The second component of `unitConeTensorHom` at `(Q I, Q P)`, for a K-injective `I` and a
K-flat `P`, under the identification `DerivedCone.unitConeπ₂Iso`. -/
theorem unitConeTensorHom_hom₂_kInjective_kFlat
    (hi : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso i Li αi A).hom ⊗ₘ (DerivedCone.objQIso i Li αi B).hom) ≫
          Functor.LaxMonoidal.μ Q ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Li (Q.obj A) (Q.obj B) ≫ Li.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso i Li αi (A ⊗ B)).hom)
    (hj : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso j Lj αj A).hom ⊗ₘ (DerivedCone.objQIso j Lj αj B).hom) ≫
          Functor.LaxMonoidal.μ Q ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Lj (Q.obj A) (Q.obj B) ≫ Lj.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso j Lj αj (A ⊗ B)).hom)
    (hε : ∀ Y : HomotopyCategory 𝒢 (ComplexShape.up ℤ),
      Lj.map (r.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
        αj.hom.app ((r.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))
    (I : CochainComplex.KInjectives 𝒜) (P : CochainComplex.KFlat 𝒜) :
    (((unitConeTensorHom adj αi).app (Q.obj I.obj)).app (Q.obj P.obj)).hom₂ ≫
        (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app (Q.obj I.obj ⊗ Q.obj P.obj) =
      (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app (Q.obj I.obj) ▷ Li.obj (Q.obj P.obj) ≫
        Functor.LaxMonoidal.μ Li (r.rightDerivedFunctor.obj (Lj.obj (Q.obj I.obj)))
          (Q.obj P.obj) ≫
        Li.map (adj'.projectionMorphism (Lj.obj (Q.obj I.obj)) (Q.obj P.obj) ≫
          r.rightDerivedFunctor.map (Functor.LaxMonoidal.μ Lj (Q.obj I.obj) (Q.obj P.obj))) := by
  have : I.obj.IsKInjective := I.property
  have hfac : (facApp (DerivedCone.whiskeredUnit i adj) I).hom₂ ≫
        (DerivedCone.nearbyUnitOnComplexes (r := r) αi αj).app I.obj =
      (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app (Q.obj I.obj) := by
    rw [← DerivedCone.unitConeUnit_hom₂ adj αi αj I.obj,
      DerivedCone.derivedConeTriangleUnit_app_of_isKInjective]
    exact Iso.hom_inv_id_triangle_hom₂_assoc
      ((DerivedCone.derivedConeTriangleFac (DerivedCone.whiskeredUnit i adj)).app I) _
  rw [unitConeTensorHom, derivedConeTensorHom_app_app, dChainApp_hom₂]
  exact hom₂_aux hfac (DerivedCone.unitConeUnit_hom₂ adj αi αj (I.obj ⊗ P.obj))
    ((DerivedCone.unitConeπ₂Iso adj αi αj).hom.naturality (μIsoKFlat I.obj P).inv)
    (unitCone_core adj αi αj adj' hi hj hε I.obj P.obj)
    ((Lj ⋙ r.rightDerivedFunctor ⋙ Li).mapIso (μIsoKFlat I.obj P)).hom_inv_id

/-- **Second component.** Under the identification `DerivedCone.unitConeπ₂Iso` of the second
vertex of the derived cone triangle with `Lj ⋙ R(r) ⋙ Li`, the second component of
`unitConeTensorHom` at `(X, Y)` is the tensorator of `Li` followed by `Li` of the projection
morphism `R(r) (Lj X) ⊗ Y ⟶ R(r) (Lj X ⊗ Lj Y)` of `Lj ⊣ R(r)` and of `R(r)` of the tensorator
of `Lj`. -/
theorem unitConeTensorHom_hom₂
    (hi : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso i Li αi A).hom ⊗ₘ (DerivedCone.objQIso i Li αi B).hom) ≫
          Functor.LaxMonoidal.μ Q ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Li (Q.obj A) (Q.obj B) ≫ Li.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso i Li αi (A ⊗ B)).hom)
    (hj : ∀ A B : CochainComplex 𝒜 ℤ,
      ((DerivedCone.objQIso j Lj αj A).hom ⊗ₘ (DerivedCone.objQIso j Lj αj B).hom) ≫
          Functor.LaxMonoidal.μ Q ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        Functor.LaxMonoidal.μ Lj (Q.obj A) (Q.obj B) ≫ Lj.map (Functor.LaxMonoidal.μ Q A B) ≫
          (DerivedCone.objQIso j Lj αj (A ⊗ B)).hom)
    (hε : ∀ Y : HomotopyCategory 𝒢 (ComplexShape.up ℤ),
      Lj.map (r.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
        αj.hom.app ((r.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))
    (X Y : DerivedCategory 𝒜) :
    (((unitConeTensorHom adj αi).app X).app Y).hom₂ ≫
        (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app (X ⊗ Y) =
      (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app X ▷ Li.obj Y ≫
        Functor.LaxMonoidal.μ Li (r.rightDerivedFunctor.obj (Lj.obj X)) Y ≫
        Li.map (adj'.projectionMorphism (Lj.obj X) Y ≫
          r.rightDerivedFunctor.map (Functor.LaxMonoidal.μ Lj X Y)) := by
  have := Localization.essSurj (CochainComplex.KInjectives.ι ⋙ Q)
    (CochainComplex.KInjectives.quasiIso 𝒜)
  have : (CochainComplex.ιKFlat 𝒜 ⋙ Q).IsLocalization
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)).WKFlat :=
    inferInstanceAs (((HomologicalComplex.quasiIso 𝒜
      (ComplexShape.up ℤ)).localizerMorphismKFlat.functor ⋙ Q).IsLocalization _)
  have := Localization.essSurj (CochainComplex.ιKFlat 𝒜 ⋙ Q)
    (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)).WKFlat
  refine eq_of_naturality₂ (CochainComplex.KInjectives.ι ⋙ Q) (CochainComplex.ιKFlat 𝒜 ⋙ Q)
    (S := sourceBifunctor (DerivedCone.whiskeredUnit i adj) Li ⋙
      (Functor.whiskeringRight _ _ _).obj Triangle.π₂)
    (T := curriedTensor (DerivedCategory 𝒜) ⋙
      (Functor.whiskeringRight _ _ _).obj (Lj ⋙ r.rightDerivedFunctor ⋙ Li))
    (fun X Y => (((unitConeTensorHom adj αi).app X).app Y).hom₂ ≫
      (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app (X ⊗ Y))
    (fun X Y => (DerivedCone.unitConeπ₂Iso adj αi αj).hom.app X ▷ Li.obj Y ≫
      Functor.LaxMonoidal.μ Li (r.rightDerivedFunctor.obj (Lj.obj X)) Y ≫
      Li.map (adj'.projectionMorphism (Lj.obj X) Y ≫
        r.rightDerivedFunctor.map (Functor.LaxMonoidal.μ Lj X Y)))
    (fun f Y => ?_) (fun X _ _ g => ?_) (fun f Y => ?_) (fun X _ _ g => ?_)
    (fun I P => unitConeTensorHom_hom₂_kInjective_kFlat adj αi αj adj' hi hj hε I P) X Y
  · exact DerivedCone.paste₂
      (map_app_app_naturality_left (unitConeTensorHom adj αi) Triangle.π₂ f Y)
      ((DerivedCone.unitConeπ₂Iso adj αi αj).hom.naturality (f ▷ Y))
  · exact DerivedCone.paste₂
      (map_app_app_naturality_right (unitConeTensorHom adj αi) Triangle.π₂ X g)
      ((DerivedCone.unitConeπ₂Iso adj αi αj).hom.naturality (X ◁ g))
  · exact whiskerRight_μ_map_natural_left Li Y
      ((DerivedCone.unitConeπ₂Iso adj αi αj).hom.naturality f)
      (projectionMorphism_map_μ_natural_left adj' f Y)
  · exact whiskerLeft_μ_map_natural_right Li ((DerivedCone.unitConeπ₂Iso adj αi αj).hom.app X) g
      (projectionMorphism_map_μ_natural_right adj' X g)

end Monoidal

end Derived

end Langlands.DerivedTensorCone
