import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartAgreement
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.RootAnnihilator

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ApartmentEmbedding

open ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {Φ Φ' : BG.Apartment → BM.ReducedBuilding}

/-- An equivariant embedding of the apartment, read in its chart around a point `z`: the
translate of `z` by `v` goes to the translate of `Φ z` by `v`. -/
theorem exists_chart_of_isNormalizerApartmentEmbedding
    (hΦ : IsNormalizerApartmentEmbedding BG BM eM Φ) (z : BG.Apartment) :
    ∃ (h : rationalPoints M) (φ : BG.S ⟶ BM.S) (y : BM.Apartment),
      IsChartTorusMap BG BM eM 1 h φ ∧
      ∀ v : V BG.S, Φ ((Submodule.Quotient.mk v : TranslationSpace BG.i) +ᵥ z) =
        BM.chartTranslate h φ y v := by
  obtain ⟨h, φ, hφ, a, ha, hav⟩ := hΦ.apartment
  exact ⟨h, φ, a z, hφ, fun v => by rw [ha, hav]; rfl⟩

/-- Two `V(S) ⋊ N_G(S)(F)`-equivariant embeddings of the apartment whose images meet are
equal. -/
theorem eq_of_isNormalizerApartmentEmbedding
    {m : MetricSpace BM.ReducedBuilding} (hm : IsChartMetric BM m)
    (R : RelativeRootReflectionData BG.i)
    (hΦ : IsNormalizerApartmentEmbedding BG BM eM Φ)
    (hΦ' : IsNormalizerApartmentEmbedding BG BM eM Φ')
    (hne : (Set.range Φ ∩ Set.range Φ').Nonempty) : Φ = Φ' := by
  obtain ⟨_, ⟨z₁, rfl⟩, ⟨z₂, hz⟩⟩ := hne
  obtain ⟨h₁, φ₁, y₁, hφ₁, e₁⟩ := exists_chart_of_isNormalizerApartmentEmbedding hΦ z₁
  obtain ⟨h₂, φ₂, y₂, hφ₂, e₂⟩ := exists_chart_of_isNormalizerApartmentEmbedding hΦ' z₂
  have h0 : BM.chartTranslate h₁ φ₁ y₁ 0 = BM.chartTranslate h₂ φ₂ y₂ 0 := by
    rw [← e₁, ← e₂, Submodule.Quotient.mk_zero, zero_vadd, zero_vadd, hz]
  have hC := hm.chartTranslate_eq hφ₁ hφ₂ h0
  -- `Φ z = Φ' (t₀ + z)` with `t₀ = z₂ - z₁`
  have hshift : ∀ z : BG.Apartment, Φ z = Φ' ((z₂ -ᵥ z₁) +ᵥ z) := by
    intro z
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (z -ᵥ z₁)
    have hz' : z = (Submodule.Quotient.mk v : TranslationSpace BG.i) +ᵥ z₁ := by
      rw [hv, vsub_vadd]
    rw [hz', vadd_comm, vsub_vadd, e₁, e₂, hC]
  -- the shift is fixed by the normalizer, hence zero
  have hfix : ∀ n : normalizerPoints BG.i, translationAction BG.i n (z₂ -ᵥ z₁) = z₂ -ᵥ z₁ := by
    intro n
    have h1 := hshift (n • z₁)
    rw [hΦ.map_smul, hshift, ← hΦ'.map_smul, KPApartmentData.smul_vadd] at h1
    exact vadd_right_cancel _ (hΦ'.injective h1)
  have ht := eq_zero_of_forall_translationAction_eq R _ hfix
  funext z
  rw [hshift, ht, zero_vadd]

end Langlands.Geometry.Building.ApartmentEmbedding
