import Langlands.Correspondence.Laumon.ChartConePushforwardGalois
import Langlands.Correspondence.Laumon.ChartConePushforwardNaturality
import Langlands.Correspondence.Laumon.ChartConeSystemExists

/-!
# Galois equivariance of the pushforward exchange of vanishing cycles

For a map of strict charts `c` over a map `π` of arithmetic charts, the third vertex of the
pushforward exchange of the specialization cones, composed with the cone map of the base change
map of the projection square, intertwines the arithmetic actions on the specialization cones of
the two strict charts, through the base change map of the Galois square of the special fibres
(`strictChartConeGaloisChase`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.DerivedCone

/-- **Intertwining of the arithmetic actions on cones.** Let `E` be an exchange of triangle
functors along `Rc`, `Rcs`, and `gal₁`, `gal₂` exchanges of the triangle functors along
endofunctors, joined by the squares `bcC`, `bcS` so that the cube of third vertices commutes at
`B₁`. If `β : B₂ ⟶ Rc B₁` intertwines the maps `α₂ : G₂ B₂ ⟶ B₂` and `α₁ : G₁ B₁ ⟶ B₁` through
`bcC`, then the third vertex of `T₂ β` followed by `E` intertwines the composites of the
exchanges with the cone maps of `α₂` and `α₁`, through `bcS`. -/
theorem cone_action_intertwining {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
    {T₁ : C₁ ⥤ Triangle D₁} {T₂ : C₂ ⥤ Triangle D₂} {Rc : C₁ ⥤ C₂} {Rcs : D₁ ⥤ D₂}
    {G₁ : C₁ ⥤ C₁} {G₂ : C₂ ⥤ C₂} {H₁ : D₁ ⥤ D₁} {H₂ : D₂ ⥤ D₂}
    {_ : Rcs.CommShift ℤ} {_ : H₁.CommShift ℤ} {_ : H₂.CommShift ℤ}
    {E : Rc ⋙ T₂ ⟶ T₁ ⋙ Rcs.mapTriangle}
    {gal₁ : T₁ ⋙ H₁.mapTriangle ⟶ G₁ ⋙ T₁} {gal₂ : T₂ ⋙ H₂.mapTriangle ⟶ G₂ ⋙ T₂}
    {bcC : Rc ⋙ G₂ ⟶ G₁ ⋙ Rc} {bcS : Rcs ⋙ H₂ ⟶ H₁ ⋙ Rcs} {B₁ : C₁}
    (hstep1 : H₂.map (E.app B₁).hom₃ ≫ bcS.app ((T₁.obj B₁).obj₃) ≫
        Rcs.map (gal₁.app B₁).hom₃ =
      (gal₂.app (Rc.obj B₁)).hom₃ ≫ (T₂.map (bcC.app B₁)).hom₃ ≫ (E.app (G₁.obj B₁)).hom₃)
    {B₂ : C₂} {β : B₂ ⟶ Rc.obj B₁} {α₁ : G₁.obj B₁ ⟶ B₁} {α₂ : G₂.obj B₂ ⟶ B₂}
    (hstep2 : G₂.map β ≫ bcC.app B₁ ≫ Rc.map α₁ = α₂ ≫ β) :
    H₂.map ((T₂.map β).hom₃ ≫ (E.app B₁).hom₃) ≫ bcS.app ((T₁.obj B₁).obj₃) ≫
        Rcs.map ((gal₁.app B₁).hom₃ ≫ (T₁.map α₁).hom₃) =
      ((gal₂.app B₂).hom₃ ≫ (T₂.map α₂).hom₃) ≫ (T₂.map β).hom₃ ≫ (E.app B₁).hom₃ := by
  have nE : (E.app (G₁.obj B₁)).hom₃ ≫ Rcs.map (T₁.map α₁).hom₃ =
      (T₂.map (Rc.map α₁)).hom₃ ≫ (E.app B₁).hom₃ :=
    (Langlands.Henniart.Laumon.triangle_naturality_hom₃ E α₁).symm
  have nG : H₂.map (T₂.map β).hom₃ ≫ (gal₂.app (Rc.obj B₁)).hom₃ =
      (gal₂.app B₂).hom₃ ≫ (T₂.map (G₂.map β)).hom₃ :=
    Langlands.Henniart.Laumon.triangle_naturality_hom₃ gal₂ β
  have h2 : (T₂.map (G₂.map β)).hom₃ ≫ (T₂.map (bcC.app B₁)).hom₃ ≫
      (T₂.map (Rc.map α₁)).hom₃ = (T₂.map α₂).hom₃ ≫ (T₂.map β).hom₃ := by
    rw [← Pretriangulated.comp_hom₃, ← Pretriangulated.comp_hom₃, ← Pretriangulated.comp_hom₃,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hstep2]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hstep1, nE, reassoc_of% nG, reassoc_of% h2]

/-- **Transport of an intertwining along isomorphisms.** Let `bcS : Rs ⋙ H₂ ⟶ H₁ ⋙ Rs` and let
`V = m ≫ t`, where `m` and `t` are conjugates of `n` and `e` by the isomorphisms `xb`, `xc`, `x₁`,
and the actions `a₁`, `a₂` are conjugates of `φ₁`, `φ₂`. If `n ≫ e` intertwines `φ₂` and `φ₁`
through `bcS`, then `V` intertwines `a₂` and `a₁` through `bcS`. -/
theorem transport_action_intertwining {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    {H₁ : D₁ ⥤ D₁} {H₂ : D₂ ⥤ D₂} {Rs : D₁ ⥤ D₂} {bcS : Rs ⋙ H₂ ⟶ H₁ ⋙ Rs}
    {Zb Zc Wb Wc : D₂} {Z₁ W₁ : D₁}
    {V : Zb ⟶ Rs.obj Z₁} {m : Zb ⟶ Zc} {t : Zc ⟶ Rs.obj Z₁} (hV : V = m ≫ t)
    {xb : Zb ≅ Wb} {xc : Zc ≅ Wc} {x₁ : Z₁ ≅ W₁} {n : Wb ⟶ Wc} {e : Wc ⟶ Rs.obj W₁}
    (hm : m = xb.hom ≫ n ≫ xc.inv) (ht : t = xc.hom ≫ e ≫ Rs.map x₁.inv)
    {a₁ : H₁.obj Z₁ ⟶ Z₁} {a₂ : H₂.obj Zb ⟶ Zb} {φ₁ ψ₁ : H₁.obj W₁ ⟶ W₁}
    {φ₂ ψ₂ : H₂.obj Wb ⟶ Wb}
    (ha₁ : a₁ = H₁.map x₁.hom ≫ φ₁ ≫ x₁.inv) (ha₂ : a₂ = H₂.map xb.hom ≫ φ₂ ≫ xb.inv)
    (hφ₁ : φ₁ = ψ₁) (hφ₂ : φ₂ = ψ₂)
    (hchase : H₂.map (n ≫ e) ≫ bcS.app W₁ ≫ Rs.map ψ₁ = ψ₂ ≫ n ≫ e) :
    H₂.map V ≫ bcS.app Z₁ ≫ Rs.map a₁ = a₂ ≫ V := by
  subst hV hm ht ha₁ ha₂ hφ₁ hφ₂
  have hn : H₂.map (Rs.map x₁.inv) ≫ bcS.app Z₁ = bcS.app W₁ ≫ Rs.map (H₁.map x₁.inv) :=
    bcS.naturality x₁.inv
  have hx : Rs.map (H₁.map x₁.inv) ≫ Rs.map (H₁.map x₁.hom) = 𝟙 _ := by
    rw [← Rs.map_comp, ← H₁.map_comp, Iso.inv_hom_id, H₁.map_id, Rs.map_id]
  rw [Functor.map_comp, Category.assoc] at hchase
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hn, reassoc_of% hx, reassoc_of% hchase]

end Langlands.DerivedCone

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

section Chase

variable (ι : A →+* endStrictRing k) {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)}
  {f₂ : X₂ ⟶ Spec (.of A)} (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)

local notation "c" => strictChartMap ι v hv
local notation "cₛ" => strictChartSpecialMap ι v hv

set_option maxHeartbeats 300000 in
/-- **The cone-level Galois chase.** On the specialization cones, the third vertex of the cone map
of the base change map of the projection square, followed by the pushforward exchange, intertwines
the arithmetic actions (the Galois exchange followed by the cone map of `L(g_σ)^* B^nr ⟶ B^nr`)
of the two strict charts, through the base change map of the Galois square of the special
fibres. -/
theorem strictChartConeGaloisChase (B : 𝔻(X₁)) :
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).map
        (((chartConeTriangle Λ f₂).map
            ((CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι v hv)).app B)).hom₃ ≫
          ((strictChartConePushforwardExchange Λ ι v hv).app
            (L((strictChartProjection ι f₁)^*⟦Λ⟧).obj B)).hom₃) ≫
      (CondensedRing.baseChangeMap Λ (strictChartSpecialGaloisSquare ι v hv σ hσ)).app
          ((chartConeTriangle Λ f₁).obj (L((strictChartProjection ι f₁)^*⟦Λ⟧).obj B)).obj₃ ≫
      R((cₛ)_*⟦Λ⟧).map
        (((chartGaloisExchange Λ f₁ σ hσ).app (L((strictChartProjection ι f₁)^*⟦Λ⟧).obj B)).hom₃ ≫
          ((chartConeTriangle Λ f₁).map ((leftDerivedUpperStarCompOfEq Λ
            (strictChartGalois_projection (f := f₁) σ hσ)).inv.app B)).hom₃) =
    (((chartGaloisExchange Λ f₂ σ hσ).app
          (L((strictChartProjection ι f₂)^*⟦Λ⟧).obj (R((v)_*⟦Λ⟧).obj B))).hom₃ ≫
        ((chartConeTriangle Λ f₂).map ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (f := f₂) σ hσ)).inv.app (R((v)_*⟦Λ⟧).obj B))).hom₃) ≫
      ((chartConeTriangle Λ f₂).map
          ((CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι v hv)).app B)).hom₃ ≫
      ((strictChartConePushforwardExchange Λ ι v hv).app
        (L((strictChartProjection ι f₁)^*⟦Λ⟧).obj B)).hom₃ := by
  have hstep1 := strictChartConePushforwardGalois Λ ι v hv σ hσ
    (L((strictChartProjection ι f₁)^*⟦Λ⟧).obj B)
  have hstep2 := strictChartProjection_baseChangeMap_galois Λ ι v hv σ hσ B
  exact_opaque_unfolding []
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor,
      chartConeTriangle, chartGaloisExchange, strictChartConePushforwardExchange,
      AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap,
      AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
    (cone_action_intertwining hstep1 hstep2)

set_option maxHeartbeats 400000 in
/-- **Galois equivariance of the chosen pushforward exchange.** For systems of maps whose maps
and arithmetic actions are transported from the functorial cones of specialization, the map on
vanishing cycles of an arithmetic complex obtained from the chosen pushforward exchange
intertwines the arithmetic actions of the two strict charts, through the base change map of the
Galois square of the special fibres. -/
theorem chosenChartPushforwardExchange_galois
    (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (S₁ : VanishingCyclesMaps ι f₁) (S₂ : VanishingCyclesMaps ι f₂)
    (hmap₂ : ∀ {K K' : 𝔻(strictChart ι f₂)} (g : K ⟶ K'),
      S₂.map Λ g = (chartSpecializationCone (ι := ι) Λ f₂ h).transportMap
        (chartVanishingTriangle_distinguished (ι := ι) Λ f₂) g)
    (hact₁ : ∀ (B : 𝔻(X₁)) (σ : Gal(endGenericClosure k/endField k))
        (hσ : (strictRingGalois σ).comp ι = ι),
      S₁.act Λ B σ hσ =
        (chartSpecializationCone (ι := ι) Λ f₁ h).transportHom
          (chartVanishingTriangle_distinguished (ι := ι) Λ f₁)
          (chartSpecializationCone (ι := ι) Λ f₁ h)
          (chartVanishingTriangle_distinguished (ι := ι) Λ f₁)
          L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧) (chartActTriangle Λ f₁ h B σ hσ).hom₃)
    (hact₂ : ∀ (B : 𝔻(X₂)) (σ : Gal(endGenericClosure k/endField k))
        (hσ : (strictRingGalois σ).comp ι = ι),
      S₂.act Λ B σ hσ =
        (chartSpecializationCone (ι := ι) Λ f₂ h).transportHom
          (chartVanishingTriangle_distinguished (ι := ι) Λ f₂)
          (chartSpecializationCone (ι := ι) Λ f₂ h)
          (chartVanishingTriangle_distinguished (ι := ι) Λ f₂)
          L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧) (chartActTriangle Λ f₂ h B σ hσ).hom₃)
    (B : 𝔻(X₁)) :
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).map
        (vanishingCyclesArithmeticExchange ι v hv Λ S₂
          (fun K => (chosenChartPushforwardExchange Λ ι v hv h K).hom₃) B) ≫
      (CondensedRing.baseChangeMap Λ (strictChartSpecialGaloisSquare ι v hv σ hσ)).app
        (vanishingCycles (ι := ι) Λ f₁ B) ≫
      R((cₛ)_*⟦Λ⟧).map (S₁.act Λ B σ hσ) =
    S₂.act Λ (R((v)_*⟦Λ⟧).obj B) σ hσ ≫
      vanishingCyclesArithmeticExchange ι v hv Λ S₂
        (fun K => (chosenChartPushforwardExchange Λ ι v hv h K).hom₃) B := by
  have hV : vanishingCyclesArithmeticExchange ι v hv Λ S₂
      (fun K => (chosenChartPushforwardExchange Λ ι v hv h K).hom₃) B =
      S₂.map Λ ((CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι v hv)).app B) ≫
        (chosenChartPushforwardExchange Λ ι v hv h (strictChartPullback Λ ι f₁ B)).hom₃ := rfl
  have hm := hmap₂ ((CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι v hv)).app B)
  have ht := chosenChartPushforwardExchange_hom₃ Λ ι v hv h (strictChartPullback Λ ι f₁ B)
  have ha₁ := hact₁ B σ hσ
  have ha₂ := hact₂ (R((v)_*⟦Λ⟧).obj B) σ hσ
  have hφ₁ := chartActTriangle_hom₃_eq_galoisExchange Λ f₁ σ hσ h B
  have hφ₂ := chartActTriangle_hom₃_eq_galoisExchange Λ f₂ σ hσ h (R((v)_*⟦Λ⟧).obj B)
  have hchase := strictChartConeGaloisChase Λ ι v hv σ hσ B
  exact_opaque_unfolding []
    [chartGaloisExchange, strictChartConePushforwardExchange, chosenChartPushforwardExchange,
      chartActTriangle, AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap,
      AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
    (transport_action_intertwining hV hm ht ha₁ ha₂ hφ₁ hφ₂ hchase)

end Chase

end Langlands.Henniart.Laumon
