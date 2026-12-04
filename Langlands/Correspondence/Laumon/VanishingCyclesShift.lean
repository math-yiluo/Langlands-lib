import Langlands.Correspondence.Laumon.VanishingCyclesComparisons

/-!
# Shifts of vanishing cycles on strict charts

The specialization is the derived generic-fibre adjunction unit pulled back to
the special fibre. Compatibility of its components with shifts yields an
isomorphism between the third vertices of the corresponding triangles.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private def chosenCoconeShiftIso {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] (σ : F ⟶ G)
    [NatTrans.CommShift σ ℤ] (K : C) (n : ℤ) :
    (chosenCoconeTriangle (σ.app ((shiftFunctor C n).obj K))).obj₃ ≅
      (shiftFunctor D n).obj (chosenCoconeTriangle (σ.app K)).obj₃ := by
  let T := chosenCoconeTriangle (σ.app K)
  let T' := chosenCoconeTriangle (σ.app ((shiftFunctor C n).obj K))
  let e₁ := (F.commShiftIso n).app K
  let e₂ := (G.commShiftIso n).app K
  exact Triangle.π₃.mapIso <| isoTriangleOfIso₁₂ T' ((Triangle.shiftFunctor D n).obj T)
    (chosenCoconeTriangle_distinguished _)
    (Triangle.shift_distinguished T (chosenCoconeTriangle_distinguished _) n)
    e₁ (n.negOnePow • e₂) (by
      change σ.app ((shiftFunctor C n).obj K) ≫ (n.negOnePow • e₂.hom) =
        e₁.hom ≫ (n.negOnePow • (shiftFunctor D n).map (σ.app K))
      simp only [Linear.comp_units_smul]
      exact congrArg (n.negOnePow • ·) (NatTrans.shift_app_comm σ n K).symm)

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

local notation "DΛ[" Z "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology Z) Ab) (condensedRingObj Λ Z))

set_option maxHeartbeats 150000 in
/-- The vanishing cycles of a shifted input on the strict chart are the shifted
vanishing cycles of the input. -/
def chartVanishingCyclesShiftIso (K : DΛ[strictChart ι f]) (n : ℤ) :
    chartVanishingCycles Λ f ((shiftFunctor _ n).obj K) ≅
      (shiftFunctor _ n).obj (chartVanishingCycles Λ f K) := by
  let M := traitNearbyModel ι f
  let F := L((M.i)^*⟦Λ⟧)
  let adj := derivedUpperStarLowerStarAdjunction Λ M.j
  let G := (L((M.j)^*⟦Λ⟧) ⋙ R((M.j)_*⟦Λ⟧)) ⋙ F
  let σ : F ⟶ G := F.leftUnitor.inv ≫ Functor.whiskerRight adj.unit F
  letI : NatTrans.CommShift σ ℤ := by
    change NatTrans.CommShift (F.leftUnitor.inv ≫ Functor.whiskerRight adj.unit F) ℤ
    infer_instance
  have hσ (K₀ : DΛ[strictChart ι f]) : σ.app K₀ = chartSpecialization Λ f K₀ := by
    rw [chartSpecialization_eq]
    change (𝟙 _) ≫ F.map (adj.unit.app K₀) = F.map (adj.unit.app K₀)
    exact Category.id_comp _
  change (chosenCoconeTriangle (chartSpecialization Λ f ((shiftFunctor _ n).obj K))).obj₃ ≅
    (shiftFunctor _ n).obj (chosenCoconeTriangle (chartSpecialization Λ f K)).obj₃
  rw [← hσ ((shiftFunctor _ n).obj K), ← hσ K]
  exact chosenCoconeShiftIso σ K n

/-- Vanishing cycles on the arithmetic chart commute with cohomological shifts. -/
def vanishingCyclesShiftIso (B : DΛ[X]) (n : ℤ) :
    vanishingCycles Λ (ι := ι) f ((shiftFunctor _ n).obj B) ≅
      (shiftFunctor _ n).obj (vanishingCycles Λ (ι := ι) f B) :=
  chartVanishingCyclesIsoOfIso Λ f
    ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).app B) ≪≫
    chartVanishingCyclesShiftIso Λ f (strictChartPullback Λ ι f B) n

end Langlands.Henniart.Laumon
