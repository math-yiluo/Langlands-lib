import Langlands.Correspondence.Laumon.ChartConeGaloisCube
import Langlands.CategoryTheory.MateCube
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
import Langlands.Tactic.OpaqueElaboration
import Langlands.Correspondence.Laumon.DerivedBaseChangePasting

/-!
# The Galois cube of the pushforward exchange of specialization cones

For a map of strict charts `c`, the right mate of the pullback exchange of the specialization
cones (the pushforward exchange `strictChartConePushforwardExchange`) commutes with the Galois
exchanges of the two strict charts, through the base change maps of the Galois squares of the
strict charts and of their special fibres (`strictChartConePushforwardGalois`). This is the right
mate, along the derived pullback-pushforward adjunctions, of the Galois cube of the pullback
exchange (`strictChartConeGaloisCube`).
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

namespace Langlands.CategoryTheory

/-- The counit transpose of the exchange morphism of a square of left adjoints is the square
followed by the counit. -/
theorem exchangeRight_counit {A B A' B' : Type*} [Category* A] [Category* B] [Category* A']
    [Category* B'] {Lf : B ⥤ A} {Rf : A ⥤ B} {Lf' : B' ⥤ A'} {Rf' : A' ⥤ B'} {G : B ⥤ B'}
    {G' : A ⥤ A'} (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (θ : G ⋙ Lf' ≅ Lf ⋙ G') (K : A) :
    Lf'.map ((Adjunction.exchangeRight af af' θ).app K) ≫ af'.counit.app (G'.obj K) =
      θ.hom.app (Rf.obj K) ≫ G'.map (af.counit.app K) := by
  rw [Adjunction.exchangeRight_app]
  simp

/-- Cancelling isomorphisms on both sides of a commutative square: from
`c₂ ≫ m ≫ n = x ≫ F.map c₁` with `c₂'` a left inverse of `c₂` and `c₁'` a right inverse of `c₁`,
one gets `m ≫ n ≫ F.map c₁' = c₂' ≫ x`. -/
theorem comp_map_inv_eq_of_hom_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A₀ A₁ A₂ : D} {Y Y' : C} {c₂ : A₀ ⟶ A₁} {c₂' : A₁ ⟶ A₀} (hc₂ : c₂' ≫ c₂ = 𝟙 A₁)
    {m : A₁ ⟶ A₂} {n : A₂ ⟶ F.obj Y'} {x : A₀ ⟶ F.obj Y} {c₁ : Y ⟶ Y'} {c₁' : Y' ⟶ Y}
    (hc₁ : c₁ ≫ c₁' = 𝟙 Y) (h : c₂ ≫ m ≫ n = x ≫ F.map c₁) :
    m ≫ n ≫ F.map c₁' = c₂' ≫ x := by
  rw [← Category.id_comp (m ≫ n ≫ F.map c₁'), ← hc₂, Category.assoc, reassoc_of% h,
    ← F.map_comp, hc₁, F.map_id, Category.comp_id]

end Langlands.CategoryTheory

namespace Langlands.DerivedCone

section Counit

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {Ls : D₂ ⥤ D₁} {Rs : D₁ ⥤ D₂}
  [Ls.CommShift ℤ] [Rs.CommShift ℤ]
  (a : L ⊣ R) (b : Ls ⊣ Rs) [b.CommShift ℤ]
  {T₁ : C₁ ⥤ Triangle D₁} {T₂ : C₂ ⥤ Triangle D₂}
  (e : T₂ ⋙ Ls.mapTriangle ⟶ L ⋙ T₁)

/-- The counit transpose of the third vertex of the right mate of a square of triangle
functors is the third vertex of the square followed by the counit. -/
theorem triangleExchangeRight_hom₃_counit (K : C₁) :
    Ls.map ((triangleExchangeRight a b e).app K).hom₃ ≫ b.counit.app ((T₁ ⋙ Triangle.π₃).obj K) =
      (triangleSquareπ₃ e).app (R.obj K) ≫ (T₁ ⋙ Triangle.π₃).map (a.counit.app K) := by
  rw [triangleExchangeRight_hom₃]
  exact mateEquiv_counit a b (triangleSquareπ₃ e) K

end Counit

/-- **Right mates of a cube of triangle functors.** Let `e` be a square of triangle functors
between left adjoints, with right mate `E`, and let `γ₁`, `γ₂` be exchanges of the triangle
functors along endofunctors `G₁, G₂, H₁, H₂`, joined by the squares `qC`, `qD` of left adjoints,
whose right mates are `bc`, `bd`. If the cube of third vertices commutes, then so does the square
of third vertices of the right mates. The shift compatibilities are implicit arguments, so that
they are read from the other arguments. -/
theorem triangleExchangeRight_cube {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
    {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {Ls : D₂ ⥤ D₁} {Rs : D₁ ⥤ D₂}
    {_ : Ls.CommShift ℤ} {_ : Rs.CommShift ℤ} {a : L ⊣ R} {b : Ls ⊣ Rs} {_ : b.CommShift ℤ}
    {T₁ : C₁ ⥤ Triangle D₁} {T₂ : C₂ ⥤ Triangle D₂} {e : T₂ ⋙ Ls.mapTriangle ⟶ L ⋙ T₁}
    {G₁ : C₁ ⥤ C₁} {G₂ : C₂ ⥤ C₂} {H₁ : D₁ ⥤ D₁} {H₂ : D₂ ⥤ D₂}
    {_ : H₁.CommShift ℤ} {_ : H₂.CommShift ℤ}
    {E : R ⋙ T₂ ⟶ T₁ ⋙ Rs.mapTriangle} (hE : E = triangleExchangeRight a b e)
    {γ₁ : T₁ ⋙ H₁.mapTriangle ⟶ G₁ ⋙ T₁} {γ₂ : T₂ ⋙ H₂.mapTriangle ⟶ G₂ ⋙ T₂}
    {qC : G₂ ⋙ L ≅ L ⋙ G₁} {qD : H₂ ⋙ Ls ≅ Ls ⋙ H₁}
    {bc : R ⋙ G₂ ⟶ G₁ ⋙ R} {bd : Rs ⋙ H₂ ⟶ H₁ ⋙ Rs}
    (hbc : bc = Adjunction.exchangeRight a a qC) (hbd : bd = Adjunction.exchangeRight b b qD)
    (hcube : ∀ X, Ls.map (γ₂.app X).hom₃ ≫ (e.app (G₂.obj X)).hom₃ ≫
        (T₁.map (qC.hom.app X)).hom₃ =
      qD.hom.app ((T₂.obj X).obj₃) ≫ H₁.map (e.app X).hom₃ ≫ (γ₁.app (L.obj X)).hom₃)
    (K : C₁) :
    H₂.map (E.app K).hom₃ ≫ bd.app ((T₁.obj K).obj₃) ≫ Rs.map (γ₁.app K).hom₃ =
      (γ₂.app (R.obj K)).hom₃ ≫ (T₂.map (bc.app K)).hom₃ ≫ (E.app (G₁.obj K)).hom₃ := by
  subst hE hbc hbd
  exact Langlands.CategoryTheory.mate_cube a b a b (triangleSquareπ₃ e) (triangleSquareπ₃ e)
    (triangleSquareπ₃ γ₁) qC.hom qD.hom K (γ₂.app (R.obj K)).hom₃ _
    (triangleExchangeRight_hom₃_counit a b e K) _
    (Langlands.CategoryTheory.exchangeRight_counit b b qD _) _
    (Langlands.CategoryTheory.exchangeRight_counit a a qC K) _
    (triangleExchangeRight_hom₃_counit a b e (G₁.obj K)) (hcube (R.obj K))

end Langlands.DerivedCone

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

section Cube

variable (ι : A →+* endStrictRing k) {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)}
  {f₂ : X₂ ⟶ Spec (.of A)} (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)

local notation "c" => strictChartMap ι v hv
local notation "cₛ" => strictChartSpecialMap ι v hv
local notation "c_adj" => derivedUpperStarLowerStarAdjunction Λ c
local notation "cₛ_adj" => derivedUpperStarLowerStarAdjunction Λ cₛ

set_option maxHeartbeats 1000000 in
/-- **The Galois cube of the pushforward exchange of specialization cones.** The right mate of
the pullback exchange of specialization cones along a map of strict charts commutes with the
Galois exchanges of the two strict charts, through the base change maps of the Galois squares of
the strict charts and of their special fibres. -/
theorem strictChartConePushforwardGalois (K : 𝔻(strictChart ι f₁)) :
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).map
        ((strictChartConePushforwardExchange Λ ι v hv).app K).hom₃ ≫
      (CondensedRing.baseChangeMap Λ (strictChartSpecialGaloisSquare ι v hv σ hσ)).app
          ((chartConeTriangle Λ f₁).obj K).obj₃ ≫
      R((cₛ)_*⟦Λ⟧).map ((chartGaloisExchange Λ f₁ σ hσ).app K).hom₃ =
    ((chartGaloisExchange Λ f₂ σ hσ).app (R((c)_*⟦Λ⟧).obj K)).hom₃ ≫
      ((chartConeTriangle Λ f₂).map
          ((CondensedRing.baseChangeMap Λ (strictChartGaloisSquare ι v hv σ hσ)).app K)).hom₃ ≫
      ((strictChartConePushforwardExchange Λ ι v hv).app
          (L((strictChartGalois f₁ σ hσ)^*⟦Λ⟧).obj K)).hom₃ :=
  by
  have hcube := strictChartConeGaloisCube Λ ι v hv σ hσ
  have hbc : CondensedRing.baseChangeMap Λ (strictChartGaloisSquare ι v hv σ hσ) =
      Adjunction.exchangeRight c_adj c_adj
        (pullbackSquareComparison Λ (strictChartGaloisSquare ι v hv σ hσ)) := rfl
  have hbd : CondensedRing.baseChangeMap Λ (strictChartSpecialGaloisSquare ι v hv σ hσ) =
      Adjunction.exchangeRight cₛ_adj cₛ_adj
        (pullbackSquareComparison Λ (strictChartSpecialGaloisSquare ι v hv σ hσ)) := rfl
  have hE : strictChartConePushforwardExchange Λ ι v hv =
      triangleExchangeRight c_adj cₛ_adj (strictChartConePullbackExchange Λ ι v hv) := rfl
  exact_opaque_unfolding []
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor,
      chartConeTriangle, strictChartConePushforwardExchange,
      AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap]
    (triangleExchangeRight_cube hE hbc hbd hcube K)

/-- **Base change along the Galois automorphisms of strict charts.** The base change map of the
projection square of the strict charts, pulled back along the Galois automorphism of the target
chart and followed by the base change map of the Galois square, is the base change map of the
projection square, up to the identifications of the pullbacks along `g_σ ≫ pr = pr`. -/
theorem strictChartProjection_baseChangeMap_galois (B : 𝔻(X₁)) :
    L((strictChartGalois f₂ σ hσ)^*⟦Λ⟧).map
        ((CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι v hv)).app B) ≫
      (CondensedRing.baseChangeMap Λ (strictChartGaloisSquare ι v hv σ hσ)).app
        (L((strictChartProjection ι f₁)^*⟦Λ⟧).obj B) ≫
      R((c)_*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection (f := f₁) σ hσ)).inv.app B) =
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f₂) σ hσ)).inv.app
        (R((v)_*⟦Λ⟧).obj B) ≫
      (CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι v hv)).app B := by
  have hp := baseChangeMap_app_paste_hom_of_eq Λ (strictChartProjectionSquare ι v hv)
    (strictChartGaloisSquare ι v hv σ hσ) (strictChartProjectionSquare ι v hv)
    (strictChartGalois_projection (f := f₁) σ hσ) (strictChartGalois_projection (f := f₂) σ hσ) B
  have hc₂ := Iso.inv_hom_id_app (leftDerivedUpperStarCompOfEq Λ
    (strictChartGalois_projection (f := f₂) σ hσ)) (R((v)_*⟦Λ⟧).obj B)
  have hc₁ := Iso.hom_inv_id_app (leftDerivedUpperStarCompOfEq Λ
    (strictChartGalois_projection (f := f₁) σ hσ)) B
  exact_opaque_unfolding []
    [AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap,
      AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
    (Langlands.CategoryTheory.comp_map_inv_eq_of_hom_comp _ hc₂ hc₁ hp)

end Cube

end Langlands.Henniart.Laumon
