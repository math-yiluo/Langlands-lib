import Langlands.Geometry.Building.Admissible.LeviChartAlignment
import Langlands.Geometry.Building.OmegaCompatibleApartmentUniquenessProof

/-! # Central translations comparing admissible Levi embeddings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {C : ValuationBuildingData H} {f : G ⟶ H}

/-- Two admissible maps for the same homomorphism carrying the source base torus onto
a maximal split torus of the target differ by a central translation on the source. -/
theorem IsAdmissibleEnlargedMap.exists_eq_comp_centralTranslate
    {ψ₀ ψ₁ : B.EnlargedBuilding → C.EnlargedBuilding}
    (h₀ : IsAdmissibleEnlargedMap B C f ψ₀) (h₁ : IsAdmissibleEnlargedMap B C f ψ₁)
    (hf : IsMaximalSplitTorus (B.i ≫ f)) (hB : Function.Surjective B.enlargedTranslation)
    (hC : Function.Bijective C.enlargedTranslation)
    (hBinj : Function.Injective B.apartmentMap) (h₀inj : Function.Injective ψ₀) :
    ∃ w : CentralFactor G, ∀ z, ψ₁ z = ψ₀ (B.centralTranslate w z) := by
  obtain ⟨h, t, ht, a, ha, hva⟩ := h₁.apartment 1
  obtain ⟨b, hb, hvb⟩ := h₀.exists_chartEquiv hf hB hC ht
  let c : B.EnlargedApartment → B.EnlargedApartment := b.symm ∘ a
  have hbc (x : B.EnlargedApartment) : b (c x) = a x := b.apply_symm_apply _
  have hbase (x : B.EnlargedApartment) :
      ψ₁ (B.enlargedApartmentMap x) = ψ₀ (B.enlargedApartmentMap (c x)) := by
    have he : ψ₁ (B.enlargedTranslatedApartmentMap 1 x) =
        ψ₀ (B.enlargedTranslatedApartmentMap 1 (c x)) := by rw [ha, hb, hbc]
    simpa only [enlargedTranslatedApartmentMap, one_smul] using he
  have htrans (v : TranslationSpace B.i × CentralFactor G) (x : B.EnlargedApartment) :
      c (v +ᵥ x) = v +ᵥ c x := by
    obtain ⟨u, rfl⟩ := hB v
    apply b.injective
    rw [hbc, hva, hvb, hbc]
  obtain ⟨p⟩ := (inferInstance : Nonempty B.EnlargedApartment)
  let d : TranslationSpace B.i × CentralFactor G := c p -ᵥ p
  have hd (x : B.EnlargedApartment) : c x = d +ᵥ x := calc
    c x = c ((x -ᵥ p) +ᵥ p) := by rw [vsub_vadd]
    _ = (x -ᵥ p) +ᵥ c p := htrans _ _
    _ = (x -ᵥ p) +ᵥ (d +ᵥ p) := by rw [show d +ᵥ p = c p from vsub_vadd _ _]
    _ = d +ᵥ x := by rw [vadd_comm, vsub_vadd]
  have hequiv (n : normalizerPoints B.i) (x : B.EnlargedApartment) :
      c (n • x) = n • c x := by
    apply B.enlargedApartmentMap_injective hBinj
    apply h₀inj
    rw [← hbase (n • x), ← B.normalizer_smul_enlargedApartmentMap, h₁.map_smul,
      hbase x, ← B.normalizer_smul_enlargedApartmentMap, h₀.map_smul]
  let τ := AffineEquiv.constVAdd ℝ B.Apartment d.1
  have hτ (x : B.EnlargedApartment) : (c x).1 = τ x.1 :=
    congrArg (fun y : B.EnlargedApartment => y.1) (hd x)
  have hτN (n : normalizerPoints B.i) (x : B.Apartment) : τ (n • x) = n • τ x := by
    have he := congrArg (fun y : B.EnlargedApartment => y.1) (hequiv n (x, 0))
    change (c (n • (x, 0))).1 = n • (c (x, 0)).1 at he
    rw [hτ, hτ] at he
    exact he
  have hrank := rootRankOneFactorization.{u} F G B.isConnectedReductive B.S B.i
    B.isMaximalSplitTorus
  have hpair : RelativeRoot.HasOppositeFactorPairs B.i :=
    fun α hα g hg hg₁ => (hrank α hα g hg hg₁).1.exists
  have hred (x : B.Apartment) : τ x = x :=
    KPApartmentData.Apartment.ext (B.apartment.val_eq_of_equivariant_affineEquiv_of_hasOppositeFactorPairs
      B.apartment B.centralizer B.isOmegaCompatible B.isOmegaCompatible B.isConnectedReductive
      B.isMaximalSplitTorus hpair τ rfl hτN x)
  have hcentral (x : B.EnlargedApartment) :
      ψ₁ (B.enlargedApartmentMap x) = ψ₀ (B.centralTranslate d.2 (B.enlargedApartmentMap x)) := by
    rw [hbase, hd]
    exact congrArg ψ₀ (Prod.ext (congrArg B.apartmentMap (hred x.1)) (add_comm _ _))
  refine ⟨d.2, fun z => ?_⟩
  obtain ⟨g, x, rfl⟩ := B.exists_enlargedTranslatedApartmentMap z
  change ψ₁ (g • B.enlargedApartmentMap x) =
    ψ₀ (B.centralTranslate d.2 (g • B.enlargedApartmentMap x))
  rw [h₁.map_smul, hcentral, B.centralTranslate_smul, h₀.map_smul]

end Langlands.Geometry.Building.ValuationBuildingData
