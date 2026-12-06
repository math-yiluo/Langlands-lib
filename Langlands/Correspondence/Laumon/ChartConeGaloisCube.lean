import Langlands.Correspondence.Laumon.ChartPullbackConeExchangeComp
import Langlands.Correspondence.Laumon.ChartConePushforwardExchange
import Langlands.Correspondence.Laumon.ChartConeMapEquivariance
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import Langlands.Correspondence.Laumon.StrictChartGaloisExchange

/-!
# The Galois cube of the pullback exchange of specialization cones

For a map of strict charts `c`, the pullback exchange of the specialization cones along `c` and
the exchanges along the Galois automorphisms of the two strict charts form a commutative cube,
whose remaining faces are the pullback comparisons of the Galois squares of the strict charts and
of their special fibres (`strictChartConeGaloisCube`). Both composites are the exchange along the
composite morphism of chart models, by the composition law `chartPullbackConeExchange_comp_hom₃`.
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

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

section Galois

variable {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)

/-- Along the Galois automorphism of a strict chart, the pullback exchange of the specialization
cones computed through the computation units is the exchange `chartGaloisExchange`. -/
theorem chartPullbackConeExchange_galois :
    chartPullbackConeExchange Λ (traitNearbyModelGalois f σ hσ).commSq_i
      (traitNearbyModelGalois f σ hσ).commSq_j = chartGaloisExchange Λ f σ hσ := by
  have : IsIso (traitNearbyModelGalois f σ hσ).total := isIso_strictChartGalois (f := f) σ hσ
  exact chartPullbackConeExchange_eq_genExchange Λ _ _

end Galois

/-- The diagram chase of the Galois cube, in an arbitrary category: two factorizations `hA`, `hB`
of a composite exchange `Pl`, compared through the faces `qC` and `qD`. -/
private theorem cube_chase {C : Type*} [Category C] {O₀ O₁ O₂ O₃ P₀ P₁ Q₀ Q₁ : C}
    (Pl : O₀ ⟶ O₁) (uA : O₁ ⟶ O₂) (qC : O₂ ⟶ O₃) (uB : O₁ ⟶ O₃)
    (vA : O₀ ≅ P₀) (z z' : P₀ ⟶ P₁) (w : P₁ ⟶ O₂) (qD : P₀ ⟶ Q₀) (vB : O₀ ⟶ Q₀)
    (x : Q₀ ⟶ Q₁) (y y' : Q₁ ⟶ O₃)
    (hA : Pl ≫ uA = vA.hom ≫ z ≫ w) (hB : Pl ≫ uB = vB ≫ x ≫ y) (hqC : uA ≫ qC = uB)
    (hqD : vA.hom ≫ qD = vB) (hz : z = z') (hy : y = y') :
    z' ≫ w ≫ qC = qD ≫ x ≫ y' := by
  subst hz hy
  rw [← cancel_epi vA.hom, ← reassoc_of% hA, hqC, hB, ← hqD, Category.assoc]

/-- The composition isomorphisms of a square `g' ≫ p = p' ≫ g`, along its two sides, differ by
its pullback comparison. -/
private theorem compOfEq_hom_comp_pullbackSquareComparison {X Y X' Y' : Scheme.{u}}
    {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' p' p g)
    (h : g' ≫ p = p' ≫ g) (K : 𝔻(Y)) :
    (leftDerivedUpperStarCompOfEq Λ (rfl : p' ≫ g = p' ≫ g)).hom.app K ≫
        (pullbackSquareComparison Λ sq).hom.app K =
      (leftDerivedUpperStarCompOfEq Λ h).hom.app K := by
  have L : (pullbackSquareComparison Λ sq).hom.app K ≫
      (leftDerivedUpperStarCompOfEq Λ h).inv.app K =
        (leftDerivedUpperStarCompOfEq Λ (rfl : p' ≫ g = p' ≫ g)).inv.app K :=
    pullbackSquareComparison_hom_app_comp_compOfEq_inv Λ sq h K
  rw [← cancel_mono ((leftDerivedUpperStarCompOfEq Λ h).inv.app K), Category.assoc, L,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app]

section Cube

variable (ι : A →+* endStrictRing k) {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)}
  {f₂ : X₂ ⟶ Spec (.of A)} (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)

local notation "c" => strictChartMap ι v hv
local notation "cₛ" => strictChartSpecialMap ι v hv

set_option maxHeartbeats 1000000 in
/-- **The Galois cube of the pullback exchange of specialization cones.** The pullback exchange
along the map of strict charts commutes with the Galois exchanges of the two strict charts,
through the pullback comparisons of the Galois squares of the strict charts and of their special
fibres. -/
theorem strictChartConeGaloisCube (X : 𝔻(strictChart ι f₂)) :
    L((cₛ)^*⟦Λ⟧).map ((chartGaloisExchange Λ f₂ σ hσ).app X).hom₃ ≫
        ((strictChartConePullbackExchange Λ ι v hv).app
          (L((strictChartGalois f₂ σ hσ)^*⟦Λ⟧).obj X)).hom₃ ≫
        ((chartConeTriangle Λ f₁).map
          ((pullbackSquareComparison Λ (strictChartGaloisSquare ι v hv σ hσ)).hom.app X)).hom₃ =
      (pullbackSquareComparison Λ (strictChartSpecialGaloisSquare ι v hv σ hσ)).hom.app
          ((chartConeTriangle Λ f₂).obj X).obj₃ ≫
        L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map
          ((strictChartConePullbackExchange Λ ι v hv).app X).hom₃ ≫
        ((chartGaloisExchange Λ f₁ σ hσ).app (L((c)^*⟦Λ⟧).obj X)).hom₃ := by
  have sqli := (traitNearbyModelMap ι v hv).commSq_i.vert_comp
    (traitNearbyModelGalois f₂ σ hσ).commSq_i
  have sqlj := (traitNearbyModelMap ι v hv).commSq_j.horiz_comp
    (traitNearbyModelGalois f₂ σ hσ).commSq_j
  have hA := chartPullbackConeExchange_comp_hom₃ Λ (traitNearbyModelGalois f₂ σ hσ).commSq_i
    (traitNearbyModelGalois f₂ σ hσ).commSq_j (traitNearbyModelMap ι v hv).commSq_i
    (traitNearbyModelMap ι v hv).commSq_j sqli sqlj rfl rfl rfl X
  have hB := chartPullbackConeExchange_comp_hom₃ Λ (traitNearbyModelMap ι v hv).commSq_i
    (traitNearbyModelMap ι v hv).commSq_j (traitNearbyModelGalois f₁ σ hσ).commSq_i
    (traitNearbyModelGalois f₁ σ hσ).commSq_j sqli sqlj
    (strictChartGalois_comp_strictChartMap ι v hv σ hσ)
    (strictChartSpecialGaloisSquare ι v hv σ hσ).w
    (traitNearbyGenericGalois_comp_traitNearbyGenericMap ι v hv σ hσ) X
  have hqC := (triangle_map_comp_hom₃ (chartConeTriangle Λ f₁) _ _).trans
    (congrArg (fun m => ((chartConeTriangle Λ f₁).map m).hom₃)
      (compOfEq_hom_comp_pullbackSquareComparison Λ (strictChartGaloisSquare ι v hv σ hσ)
        (strictChartGalois_comp_strictChartMap ι v hv σ hσ) X))
  have hqD := compOfEq_hom_comp_pullbackSquareComparison Λ
    (strictChartSpecialGaloisSquare ι v hv σ hσ) (strictChartSpecialGaloisSquare ι v hv σ hσ).w
    ((chartConeTriangle Λ f₂).obj X).obj₃
  have hz := congrArg (fun E => L((cₛ)^*⟦Λ⟧).map (E.app X).hom₃)
    (chartPullbackConeExchange_galois Λ f₂ σ hσ)
  have hy := congrArg (fun E => (E.app (L((c)^*⟦Λ⟧).obj X)).hom₃)
    (chartPullbackConeExchange_galois Λ f₁ σ hσ)
  exact cube_chase _ _ _ _ ((leftDerivedUpperStarCompOfEq Λ rfl).app _) _ _ _ _ _ _ _ _
    hA hB hqC hqD hz hy

end Cube

end Langlands.Henniart.Laumon
