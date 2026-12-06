import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity

/-!
# Lemmas for the naturality of the comparisons at the closed pair

Abstract pasting lemmas for commutative squares (`comp₄_naturality`,
`comp₃_commShiftIso_naturality`, `kernelIdentification_square`, `stalkMap_naturality_aux`), the
comparison of third components of composites of morphisms of triangles out of a distinguished
triangle with zero first vertex (`triangleHom₃_comp_eq`), and the naturality of the shift
compatibilities of the nearby cycles of a chart and of the stalk coefficient complexes
(`chartNearbyShiftIso_naturality`, `pointStalkShiftIso_naturality`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section AbstractSquares

variable {𝒞 : Type*} [Category 𝒞]

/-- Pasting four commutative squares. -/
theorem comp₄_naturality {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ : 𝒞}
    {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ X₃} {a₄ : X₃ ⟶ X₄}
    {b₁ : Y₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂} {b₃ : Y₂ ⟶ Y₃} {b₄ : Y₃ ⟶ Y₄}
    {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂} {v₃ : X₃ ⟶ Y₃} {v₄ : X₄ ⟶ Y₄}
    (h₁ : v₀ ≫ b₁ = a₁ ≫ v₁) (h₂ : v₁ ≫ b₂ = a₂ ≫ v₂) (h₃ : v₂ ≫ b₃ = a₃ ≫ v₃)
    (h₄ : v₃ ≫ b₄ = a₄ ≫ v₄) :
    v₀ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ v₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

variable {𝒜 ℬ 𝒟 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒟]
  [HasShift 𝒜 ℤ] [HasShift ℬ ℤ] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]

/-- The shift compatibility of a composite of three functors, written as the composite of the
three shift compatibilities, is natural. -/
theorem comp₃_commShiftIso_naturality (F₁ : 𝒜 ⥤ ℬ) (F₂ : ℬ ⥤ 𝒞) (F₃ : 𝒞 ⥤ 𝒟)
    [F₁.CommShift ℤ] [F₂.CommShift ℤ] [F₃.CommShift ℤ] (n : ℤ) {X Y : 𝒜} (f : X ⟶ Y) :
    F₃.map (F₂.map (F₁.map (f⟦n⟧'))) ≫
        (F₃.mapIso (F₂.mapIso ((F₁.commShiftIso n).app Y) ≪≫ (F₂.commShiftIso n).app _) ≪≫
          (F₃.commShiftIso n).app _).hom =
      (F₃.mapIso (F₂.mapIso ((F₁.commShiftIso n).app X) ≪≫ (F₂.commShiftIso n).app _) ≪≫
          (F₃.commShiftIso n).app _).hom ≫ (F₃.map (F₂.map (F₁.map f))) ⟦n⟧' := by
  have h₁ := F₁.commShiftIso_hom_naturality f n
  have h₂ := F₂.commShiftIso_hom_naturality (F₁.map f) n
  have h₃ := F₃.commShiftIso_hom_naturality (F₂.map (F₁.map f)) n
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← F₃.map_comp_assoc, ← F₂.map_comp, h₁, F₂.map_comp, F₃.map_comp_assoc,
    ← F₃.map_comp_assoc (F₂.map ((F₁.map f) ⟦n⟧')), h₂, F₃.map_comp_assoc, h₃]

omit [HasShift ℬ ℤ] in
/-- A square of three functors with a kernel identification `bc` commutes with maps `d₁, d₂`
compatible with `g` and `y`. -/
theorem kernelIdentification_square {𝒦 𝒯 𝒮 : Type*} [Category 𝒦] [Category 𝒯] [Category 𝒮]
    (GK : 𝒦 ⥤ ℬ) (R : 𝒦 ⥤ 𝒯) (sm : 𝒯 ⥤ 𝒯) (LK : 𝒯 ⥤ ℬ) (s2 : ℬ ⥤ ℬ) (P : ℬ ⥤ 𝒮)
    (bc : GK ⟶ R ⋙ sm ⋙ LK ⋙ s2) {K₁ K₂ : 𝒦} (g : K₁ ⟶ K₂) {Y₁ Y₂ : 𝒯} (y : Y₁ ⟶ Y₂)
    (d₁ : sm.obj (R.obj K₁) ⟶ Y₁) (d₂ : sm.obj (R.obj K₂) ⟶ Y₂)
    (hd : sm.map (R.map g) ≫ d₂ = d₁ ≫ y) :
    P.map (GK.map g) ≫ P.map (bc.app K₂ ≫ s2.map (LK.map d₂)) =
      P.map (bc.app K₁ ≫ s2.map (LK.map d₁)) ≫ P.map (s2.map (LK.map y)) := by
  rw [← P.map_comp, ← P.map_comp, reassoc_of% (bc.naturality g)]
  simp only [Category.assoc, ← Functor.map_comp, hd]

/-- The naturality of the map of degree `-1` stalks induced by `e ≫ Lpt(Θ)`, the stalk shift
`p` and the degree shift `sI`, from the naturality of `Θ`. -/
theorem stalkMap_naturality_aux {𝒳 𝒮 𝒱 𝒬 ℋ : Type*} [Category 𝒳] [Category 𝒮] [Category 𝒱]
    [Category 𝒬] [Category ℋ] [HasShift 𝒮 ℤ] [HasShift 𝒬 ℤ]
    (Lx : 𝒳 ⥤ 𝒱) (Lsp : 𝒳 ⥤ 𝒮) (Lpt : 𝒮 ⥤ 𝒱) (e : Lx ≅ Lsp ⋙ Lpt) (pc : 𝒱 ⥤ 𝒬)
    (Hm1 H1 : 𝒬 ⥤ ℋ) (sI : shiftFunctor 𝒬 (2 : ℤ) ⋙ Hm1 ≅ H1)
    {X₁ X₂ : 𝒳} (M : X₁ ⟶ X₂) {Z₁ Z₂ : 𝒮} (N : Z₁ ⟶ Z₂)
    (Θ₁ : Lsp.obj X₁ ⟶ Z₁⟦(2 : ℤ)⟧) (Θ₂ : Lsp.obj X₂ ⟶ Z₂⟦(2 : ℤ)⟧)
    (hΘ : Lsp.map M ≫ Θ₂ = Θ₁ ≫ N⟦(2 : ℤ)⟧')
    (p₁ : pc.obj (Lpt.obj (Z₁⟦(2 : ℤ)⟧)) ⟶ (pc.obj (Lpt.obj Z₁)) ⟦(2 : ℤ)⟧)
    (p₂ : pc.obj (Lpt.obj (Z₂⟦(2 : ℤ)⟧)) ⟶ (pc.obj (Lpt.obj Z₂)) ⟦(2 : ℤ)⟧)
    (hp : pc.map (Lpt.map (N⟦(2 : ℤ)⟧')) ≫ p₂ = p₁ ≫ (pc.map (Lpt.map N)) ⟦(2 : ℤ)⟧') :
    Hm1.map (pc.map (Lx.map M)) ≫
        (Hm1.map (pc.map (e.hom.app X₂ ≫ Lpt.map Θ₂)) ≫ Hm1.map p₂ ≫ sI.hom.app _) =
      (Hm1.map (pc.map (e.hom.app X₁ ≫ Lpt.map Θ₁)) ≫ Hm1.map p₁ ≫ sI.hom.app _) ≫
        H1.map (pc.map (Lpt.map N)) := by
  have h1 : Lx.map M ≫ e.hom.app X₂ ≫ Lpt.map Θ₂ =
      (e.hom.app X₁ ≫ Lpt.map Θ₁) ≫ Lpt.map (N⟦(2 : ℤ)⟧') := by
    rw [reassoc_of% (e.hom.naturality M)]
    simp only [Category.assoc, ← Functor.map_comp, hΘ]
  have h3 : pc.map (Lx.map M) ≫ pc.map (e.hom.app X₂ ≫ Lpt.map Θ₂) ≫ p₂ =
      pc.map (e.hom.app X₁ ≫ Lpt.map Θ₁) ≫ p₁ ≫ (pc.map (Lpt.map N)) ⟦(2 : ℤ)⟧' := by
    have h := congrArg (fun f => pc.map f ≫ p₂) h1
    simp only [Functor.map_comp, Category.assoc] at h ⊢
    rw [h, hp]
  have h2 := sI.hom.naturality (pc.map (Lpt.map N))
  simp only [Functor.comp_map] at h2
  have h4 := congrArg (fun f => Hm1.map f ≫ sI.hom.app (pc.obj (Lpt.obj Z₂))) h3
  simp only [Functor.map_comp, Category.assoc] at h4 ⊢
  rw [h4, h2]

end AbstractSquares

section AbstractTriangle

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two composites of four morphisms of triangles out of a distinguished triangle with zero first
vertex, whose second components agree through three commutative squares, have the same third
component. -/
theorem triangleHom₃_comp_eq {T₀ T₀' T₁ T₁' T₂ T₂' T₃ T₄ : Triangle C}
    (hT₀ : T₀ ∈ distTriang C) (hz : IsZero T₀.obj₁)
    (A : T₀ ⟶ T₀') (t₂ : T₀' ⟶ T₁') (β₂ : T₁' ⟶ T₂') (τ₂ : T₂' ⟶ T₄)
    (t₁ : T₀ ⟶ T₁) (β₁ : T₁ ⟶ T₂) (τ₁ : T₂ ⟶ T₃) (Γ : T₃ ⟶ T₄)
    {a₃ : T₀.obj₃ ⟶ T₀'.obj₃} {b₁ : T₁.obj₃ ⟶ T₂.obj₃} {b₂ : T₁'.obj₃ ⟶ T₂'.obj₃}
    {c₁ : T₂.obj₃ ⟶ T₃.obj₃} {c₂ : T₂'.obj₃ ⟶ T₄.obj₃} {g₃ : T₃.obj₃ ⟶ T₄.obj₃}
    (hA : A.hom₃ = a₃) (hβ₁ : β₁.hom₃ = b₁) (hβ₂ : β₂.hom₃ = b₂) (hτ₁ : τ₁.hom₃ = c₁)
    (hτ₂ : τ₂.hom₃ = c₂) (hΓ : Γ.hom₃ = g₃)
    {m₁ : T₁.obj₂ ⟶ T₁'.obj₂} {m₂ : T₂.obj₂ ⟶ T₂'.obj₂}
    (sq₁ : A.hom₂ ≫ t₂.hom₂ = t₁.hom₂ ≫ m₁) (sq₂ : m₁ ≫ β₂.hom₂ = β₁.hom₂ ≫ m₂)
    (sq₃ : m₂ ≫ τ₂.hom₂ = τ₁.hom₂ ≫ Γ.hom₂) :
    a₃ ≫ t₂.hom₃ ≫ b₂ ≫ c₂ = (t₁.hom₃ ≫ b₁ ≫ c₁) ≫ g₃ := by
  subst hA hβ₁ hβ₂ hτ₁ hτ₂ hΓ
  have hi : IsIso T₀.mor₂ := (Triangle.isZero₁_iff_isIso₂ _ hT₀).1 hz
  have h₂ : (A ≫ t₂ ≫ β₂ ≫ τ₂).hom₂ = (t₁ ≫ β₁ ≫ τ₁ ≫ Γ).hom₂ := by
    simp only [Pretriangulated.comp_hom₂]
    rw [reassoc_of% sq₁, reassoc_of% sq₂, sq₃]
  have h := map_triangleHom₃_eq_of_isIso (𝟭 C) _ _ h₂ hi
  simpa only [Functor.id_map, Pretriangulated.comp_hom₃, Category.assoc] using h

end AbstractTriangle

section Shifts

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The shift compatibility of the nearby cycles of a chart is natural. -/
theorem chartNearbyShiftIso_naturality
    {K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') (n : ℤ) :
    ((traitNearbyModel ι f).nearbyCycles Λ).map (g⟦n⟧') ≫ (chartNearbyShiftIso Λ f K' n).hom =
      (chartNearbyShiftIso Λ f K n).hom ≫ (((traitNearbyModel ι f).nearbyCycles Λ).map g) ⟦n⟧' := by
  unfold chartNearbyShiftIso
  exact comp₃_commShiftIso_naturality L(((traitNearbyModel ι f).ε)^*⟦Λ⟧)
    R(((traitNearbyModel ι f).j)_*⟦Λ⟧) L(((traitNearbyModel ι f).i)^*⟦Λ⟧) n g

/-- The shift compatibility of the stalk coefficient complexes is natural. -/
theorem pointStalkShiftIso_naturality
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))} (g : C ⟶ C')
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ) :
    pointComplexMap Λ (L((x)^*⟦Λ⟧).map (g⟦n⟧')) ≫ (pointStalkShiftIso Λ f C' x n).hom =
      (pointStalkShiftIso Λ f C x n).hom ≫ (pointComplexMap Λ (L((x)^*⟦Λ⟧).map g)) ⟦n⟧' := by
  unfold pointStalkShiftIso
  exact comp₃_commShiftIso_naturality L((x)^*⟦Λ⟧) R((toSpecZ (Spec (.of F)))_*⟦Λ⟧)
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor n g

end Shifts

end Langlands.Henniart.Laumon
