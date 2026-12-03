import Langlands.Geometry.Building.Admissible.ClosestPoint.Chart
import Langlands.Geometry.Building.Admissible.ClosestPointStatement
import Langlands.Geometry.Building.KPCharacterValuationExtension
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence

/-! # Adapted pairs from closest points (KP Lemma 14.8.3) -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-- **KP Lemma 14.8.3.** A closest point to an adapted point over the splitting field
is adapted over the maximal unramified field. -/
theorem closestPointAdapted : ClosestPointAdaptedStatement.{u} := by
  intro F _ _ _ _ G H _ _ f hf B B' A aG ha T t s ht T' t' s' ht'
    ℓ _ _ _ _ vℓ hvℓ e hp hT hT' DG DH θG θH hθG hθH
    hGℓ CG hωG hHℓ CH hωH Bℓ B'ℓ Aℓ aGℓ _ _ _ _ hnpc hm x y₁ _ hh
  let : Mono ((GroupScheme.baseChange
      (algebraBaseMap (inertiaFixedField F) ℓ)).map t).hom.hom.left :=
    mono_of_isMaximalSplitTorus hT
  let : Mono ((GroupScheme.baseChange
      (algebraBaseMap (inertiaFixedField F) ℓ)).map t').hom.hom.left :=
    mono_of_isMaximalSplitTorus hT'
  have he : e ≠ 0 := by
    rintro rfl
    simpa using hp 0
  have huniformizer := MaximalUnramified.exists_order_eq_one F
  obtain ⟨hinj, hclosed, hconvex⟩ := IsGaloisScalarExtension.closed_convex_range B' hθH hT' he
    huniformizer B'ℓ.rootDistanceFintype hm hnpc
  have hnearest (q : DH.ReducedBuilding) :=
    existsUnique_nearestInDomain hinj hclosed hconvex hnpc q
  refine ⟨hnearest y₁, ?_⟩
  intro y hy c c'
  choose P hP using fun q => (hnearest q).exists
  have hPuniq (q : DH.ReducedBuilding) (z : B'.ReducedBuilding)
      (hz : ∀ z', dist (θH z) q ≤ dist (θH z') q) : z = P q :=
    (hnearest q).unique hz (hP q)
  have hPy : P y₁ = y := (hPuniq y₁ y hy).symm
  have hinv (σ : ℓ ≃ₐ[inertiaFixedField F] ℓ) z : vℓ (σ z) = vℓ z :=
    MaximalUnramified.valuation_invariant_of_pow F ℓ vℓ hvℓ hp σ.toRingEquiv z
  let : (MaximalUnramified.valuation F).HasExtension vℓ :=
    IntegerValuation.hasExtension_of_pow _ vℓ hp
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hchar := characterValuationKernel_le_comap (MaximalUnramified.valuation F) vℓ hinv G
  obtain ⟨cℓ, c'ℓ, hhℓ⟩ := hh
  obtain ⟨αG, hαG, hαGadd, _⟩ := hθG.apartment
  obtain ⟨αH, hαH, hαHadd, _⟩ := hθH.apartment
  obtain ⟨π, hπ⟩ := huniformizer
  have hπinv : -IntegerValuation.order (MaximalUnramified.valuation F) π⁻¹ = 1 := by
    simpa only [IntegerValuation.order, map_inv, toAdd_inv, Int.cast_neg, neg_neg] using hπ
  have hadaptedChart (g : rationalPoints G) (x₀ : B.EnlargedApartment)
      (hx₀ : B.enlargedTranslatedApartmentMap g x₀ = (x, c)) :
      ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
        B'.enlargedTranslatedApartmentMap h y₀ = (y, c') ∧
        IsAdaptedChart B B' f g x₀ h φ y₀ := by
    let gℓ := rationalExtend (inertiaFixedField F) ℓ G g
    let x₀ℓ : Bℓ.EnlargedApartment := (αG x₀.1, gℓ⁻¹ • cℓ)
    have hxg : g • B.apartmentMap x₀.1 = x := congrArg Prod.fst hx₀
    have hxℓ : Bℓ.enlargedTranslatedApartmentMap gℓ x₀ℓ = (θG x, cℓ) := by
      change Bℓ.enlargedTranslatedApartmentMap gℓ (αG x₀.1, gℓ⁻¹ • cℓ) = _
      rw [Bℓ.enlargedTranslatedApartmentMap_mk]
      refine Prod.ext ?_ rfl
      change gℓ • DG.apartmentMap (αG x₀.1) = θG x
      rw [← hαG, ← hθG.equivariant, hxg]
    obtain ⟨hℓ, φℓ, y₀ℓ, hy₀ℓ, hadaptedℓ⟩ := hhℓ.isAdaptedChart gℓ x₀ℓ hxℓ
    obtain ⟨h, φ, y₀, hbase, hchart⟩ := hθG.exists_adaptedChart_of_projection hθH ha
      (MaximalUnramified.isQuasiSplit F B.isConnectedReductive) ht
      (hT := hT) (hT' := hT') (hGℓ := hGℓ) (hHℓ := hHℓ) hωG hωH hp hinv hchar hπinv hnpc hm
      P hP hPuniq
      (fun x₁ y₂ hxy g₁ x₁₀ hx₁ => stabilizerTorus F (inertiaFixedField F)
        (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F) 1
        (by
          intro a
          change MaximalUnramified.valuation F a = MaximalUnramified.valuation F a ^ 1
          rw [pow_one])
        G H f hf B B' x₁ y₂ hxy g₁ x₁₀ hx₁)
      αG hαG hαGadd αH hαH hαHadd g x₀ (gℓ⁻¹ • cℓ) c' hℓ φℓ y₀ℓ hadaptedℓ
    have hy₁ : (B'ℓ.enlargedTranslatedApartmentMap hℓ y₀ℓ).1 = y₁ := congrArg Prod.fst hy₀ℓ
    refine ⟨h, φ, y₀, hbase.trans ?_, hchart⟩
    exact (congrArg (fun z => (P z, c')) hy₁).trans (congrArg (fun z => (z, c')) hPy)
  refine ⟨?_, hadaptedChart⟩
  obtain ⟨g, a, hg⟩ := B.exists_smul_apartmentMap x
  obtain ⟨h, φ, y₀, hy₀, hc⟩ := hadaptedChart g (a, g⁻¹ • c) (by
    rw [B.enlargedTranslatedApartmentMap_mk, hg])
  rw [← hy₀]
  exact hc.isChartTorusMap.mem_enlargedTorusLocus ha y₀

end Langlands.Geometry.Building
