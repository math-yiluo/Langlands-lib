import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.Existence
import Langlands.Geometry.Building.BoundedSubgroupFixedPointProof

/-!
# Proof of KP Proposition 14.4.1(1)

The existence and uniqueness of `V(S) ⋊ N_G(S)(F)`-equivariant embeddings `A(S) → B(M)`,
assembled from `ApartmentEmbedding.exists_isNormalizerApartmentEmbedding` and
`ApartmentEmbedding.eq_of_isNormalizerApartmentEmbedding`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

open ValuationBuildingData ApartmentEmbedding

/-- KP Proposition 14.4.1(1). -/
theorem normalizerApartmentEmbedding : NormalizerApartmentEmbeddingStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ G H M _ _ _ hG _hH hM e he A aG haG m hm eM heM BG BM
  have hDM := (h𝔅 F M hM).groupAxioms
  obtain ⟨d, hd⟩ := exists_chartMetric (𝔅.datum F M hM) hDM
  have hmono : Mono eM.hom.hom := by
    have : IsClosedImmersion e.hom.hom.left := he
    have hfac : eM.hom.hom.left ≫ m.hom.hom.left = e.hom.hom.left := by
      rw [← heM]
      rfl
    have : Mono eM.hom.hom.left := mono_of_mono_fac hfac
    exact Over.mono_of_mono_left _
  have hcen : IsCentral (aG ≫ eM) := isCentral_comp_of_isRepresentedBy hm heM
  refine ⟨fun h φ y₀ hφ hu => ?_, fun Φ Φ' hΦ hΦ' hne => ?_⟩
  · have hL : rootAnnihilator BG.i ≤ (rootAnnihilator BM.i).comap (cocharacterMapReal φ) :=
      fun v hv => cocharacterMapReal_mem_rootAnnihilator hG hM haG hcen hφ hv
    have hfix : ∀ K : Subgroup (rationalPoints M),
        IsAlgebraicallyBounded F M.X (K : Set (rationalPoints M)) →
          ∃ p : BM.ReducedBuilding, ∀ g ∈ K, g • p = p := fun K hK =>
      (boundedSubgroupFixedPoint F M hM (𝔅.datum F M hM).base (𝔅.datum F M hM).realization
        (𝔅.datum F M hM).splitting hDM.building hDM.boundedSubgroups hDM.affineStructure
        hDM.affineRootSystem.rootReflections hDM.affineRootSystem.apartmentAxioms
        hDM.affineRootSystem.compatibleApartmentFacets hDM.titsSystem K hK).1
    exact exists_isNormalizerApartmentEmbedding hd hL hfix hφ y₀ hu
  · exact eq_of_isNormalizerApartmentEmbedding hd (𝔅.datum F G hG).rootDatum hΦ hΦ' hne

end Langlands.Geometry.Building
