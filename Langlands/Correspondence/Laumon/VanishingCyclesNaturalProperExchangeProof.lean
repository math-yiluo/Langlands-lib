import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange
import Langlands.Correspondence.Laumon.ChartConeGaloisAssembly
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof

/-!
# Proof of the natural proper exchange of vanishing cycles on strict charts

The systems of maps on both strict charts are those transported from the functorial cones of
specialization (`exists_isSystem_strictChartConeSystem`), and the third components are the third
vertices of the right mates of the pullback exchange of specialization cones, transported to the
chosen vanishing-cycles triangles (`chosenChartPushforwardExchange`). The three laws of
`IsNaturalVanishingCyclesProperExchange` are
`isVanishingCyclesProperExchange_chosenChartPushforwardExchange`,
`chosenChartPushforwardExchange_naturality` and `chosenChartPushforwardExchange_galois`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- A naturality square survives replacing its two side maps by equal ones. -/
theorem comp_eq_comp_map_of_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y : D} {X' Y' : C} {m m' : X ⟶ Y} {t : X ⟶ F.obj X'} {t' : Y ⟶ F.obj Y'}
    {n n' : X' ⟶ Y'} (hm : m = m') (hn : n = n') (h : m' ≫ t' = t ≫ F.map n') :
    m ≫ t' = t ≫ F.map n := by
  subst hm hn
  exact h

/-- **Natural proper exchange of vanishing cycles on strict charts.** The systems of maps
transported from the functorial cones of specialization, with the third vertices of the chosen
pushforward exchanges of the specialization cones, satisfy the three laws of
`IsNaturalVanishingCyclesProperExchange`. -/
theorem vanishingCyclesNaturalProperExchange :
    VanishingCyclesNaturalProperExchangeStatement.{u} := by
  intro k _ A _ ι X₁ X₂ f₁ f₂ π hπ _
  have h := strictTraitGenericPointsWeaklyEtale.{u}
  obtain ⟨S₁, hS₁, hmap₁, hact₁⟩ := exists_isSystem_strictChartConeSystem ι f₁ h
  obtain ⟨S₂, hS₂, hmap₂, hact₂⟩ := exists_isSystem_strictChartConeSystem ι f₂ h
  refine ⟨S₁, S₂, hS₁, hS₂, fun Λ _ _ =>
    ⟨fun K => (chosenChartPushforwardExchange Λ ι π hπ h K).hom₃, ?_, ?_, ?_⟩⟩
  · exact fun K => ⟨_, isVanishingCyclesProperExchange_chosenChartPushforwardExchange
      Λ ι π hπ h K, rfl⟩
  · intro K K' g
    exact comp_eq_comp_map_of_eq _ (hmap₂ Λ _) (hmap₁ Λ g)
      (chosenChartPushforwardExchange_naturality Λ ι π hπ h g)
  · intro B σ hσ
    exact chosenChartPushforwardExchange_galois Λ ι π hπ σ hσ h S₁ S₂ (hmap₂ Λ) (hact₁ Λ)
      (hact₂ Λ) B

end Langlands.Henniart.Laumon
