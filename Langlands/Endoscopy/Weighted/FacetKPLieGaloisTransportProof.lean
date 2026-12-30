import Langlands.Endoscopy.Weighted.FacetTameSplitFullLattice
import Langlands.Endoscopy.Weighted.FacetGaloisDepth

/-! # The Galois action transports the Moy–Prasad Lie lattices -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Endoscopy.Weighted.Facet

namespace GaloisTransport

attribute [local instance high] GenericLie.baseChange_isAffineHom

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "H" => baseChanged F l G

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace l] [IsNonarchimedeanLocalField l] [FiniteDimensional F l] in
/-- The coefficient map is semilinear also for the adjoint action of rational points. -/
private theorem action_adjoint (σ : l ≃ₐ[F] l) (p : rationalPoints H) (X : GenericLie 𝒪[l] H) :
    genericLieCoefficientAction G σ (GenericLie.adjoint 𝒪[l] p X) =
      GenericLie.adjoint 𝒪[l] (rationalConjugate F l G σ p) (genericLieCoefficientAction G σ X) := by
  have hc (u : rationalPoints H) :
      Lie.affineBaseChangeEquiv F l G l (AffineWeil.sectionsCoeffEquiv l H u) =
        baseChangeCoeffEquiv F l G u := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]
  apply (GenericLie.equiv 𝒪[l] H).injective
  apply (Lie.kernelBaseChangeLinearEquiv F l G l).injective
  simp only [genericLieCoefficientAction_apply, GenericLie.adjoint_apply,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint, hc, baseChangeCoeffEquiv_rationalConjugate,
    adjoint_naturality]
  rfl

/-- Reindexing the scalar tests in a shifted lattice by the integer-ring automorphism. -/
private theorem shift_test (hval : IsValuationExtension F l) (σ : l ≃ₐ[F] l)
    (X : GenericLie 𝒪[l] H) (n : ℕ) (Q : GenericLie 𝒪[l] H → Prop) :
    (∀ a ∈ 𝓂[l] ^ n, Q (genericLieCoefficientAction G σ (a • X))) ↔
      ∀ a ∈ 𝓂[l] ^ n, Q (a • genericLieCoefficientAction G σ X) := by
  have hm (z : l) : z ∈ 𝒪[l] ↔ σ.toRingEquiv z ∈ 𝒪[l] := by
    change ValuativeRel.valuation l z ≤ 1 ↔ ValuativeRel.valuation l (σ.toRingEquiv z) ≤ 1
    rw [← (ValuativeRel.valuation l).vle_one_iff, ← (ValuativeRel.valuation l).vle_one_iff]
    simpa only [map_one] using (valuative hval σ z 1).symm
  let s := σ.toRingEquiv.restrict 𝒪[l] 𝒪[l] hm
  have hs : (𝓂[l] ^ n).map s = 𝓂[l] ^ n := by
    rw [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal]
  have ha (a : 𝒪[l]) : genericLieCoefficientAction G σ (a • X) =
      s a • genericLieCoefficientAction G σ X := by
    rw [genericLieCoefficientAction_apply, genericLieCoefficientAction_apply,
      GenericLie.smul_def, GenericLie.smul_def, map_smul, map_smulₛₗ, map_smul]
    rfl
  constructor
  · intro h b hb
    rw [← hs, Ideal.mem_map_of_equiv] at hb
    obtain ⟨a, ha', rfl⟩ := hb
    rw [← ha]
    exact h a ha'
  · intro h a ha'
    rw [ha]
    apply h
    rw [← hs]
    exact Ideal.mem_map_of_mem s ha'

private theorem translated_mem {J : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom J.X.hom]
    {P : ParahoricBuildingData J} {L : P.LieFiltrationData} (hL : L.IsAdjointCompatible)
    (p : rationalPoints J) (z : P.ReducedBuilding) (r : ℝ) (X : GenericLie 𝒪[l] J) :
    X ∈ L.lieFiltrationOnBuilding hL (p • z) r ↔
      GenericLie.adjoint 𝒪[l] p⁻¹ X ∈ L.lieFiltrationOnBuilding hL z r := by
  rw [← map_adjoint_lieFiltrationOnBuilding, Submodule.mem_map]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rwa [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one]
  · intro hX
    exact ⟨_, hX, by rw [← GenericLie.adjoint_mul, mul_inv_cancel, GenericLie.adjoint_one]⟩

/-- Descend to real depths and arbitrary building points by the scalar tests and
by compatibility with the adjoint action. -/
theorem building_transport (hval : IsValuationExtension F l) (D : KPBuildingDatum H)
    (hP : D.base.SatisfiesApartmentAxioms) (hL : (kpLieFiltration D hP).IsAdjointCompatible)
    (hcommon : D.base.apartment.HasCommonApartments)
    (σ : l ≃ₐ[F] l) (Φ : Equiv.Perm D.base.ReducedBuilding)
    (hΦ : D.base.toValuationBuildingData.IsEquivariantBuildingIso D.base.toValuationBuildingData
      (rationalConjugate F l G σ).toMonoidHom Φ)
    (z : D.base.ReducedBuilding) (r : ℝ) (X : GenericLie 𝒪[l] H) :
    X ∈ (kpLieFiltration D hP).lieFiltrationOnBuilding hL z r ↔
    genericLieCoefficientAction G σ X ∈ (kpLieFiltration D hP).lieFiltrationOnBuilding hL (Φ z) r := by
  obtain ⟨p, x, rfl⟩ := D.base.toValuationBuildingData.exists_smul_apartmentMap z
  rw [hΦ.2, translated_mem, translated_mem, MulEquiv.coe_toMonoidHom, ← map_inv, ← action_adjoint]
  obtain ⟨q, y, hy⟩ := D.base.toValuationBuildingData.exists_smul_apartmentMap (Φ (D.base.apartmentMap x))
  rw [← hy, translated_mem, lieFiltrationOnBuilding_apartmentMap,
    lieFiltrationOnBuilding_apartmentMap, mem_lieFiltrationReal, mem_lieFiltrationReal]
  let Y := GenericLie.adjoint 𝒪[l] p⁻¹ X
  let Q := fun Z => GenericLie.adjoint 𝒪[l] q⁻¹ Z ∈ (kpLieFiltration D hP).lieFiltration y (shiftedIndex r)
  refine Iff.trans ?_ ((shift_test hval σ Y (indexShift r) Q).trans ?_)
  · exact forall_congr' fun a => forall_congr' fun _ =>
      apartment_depth G hval D.base hP hcommon σ Φ hΦ x y q hy.symm (shiftedIndex r) (a • Y)
  · exact forall_congr' fun a => forall_congr' fun _ => by simp only [Q, Y, map_smul]

end GaloisTransport

/-- Galois conjugation transports the Lie lattices at all real depths. -/
theorem kpLieGaloisTransport : KPLieGaloisTransportStatement.{u} := by
  intro 𝔅 h𝔅 _ F _ _ _ _ l _ _ _ _ _ _ _ hval G _ hG ρ hρ hPl hLl σ y r Y
  let h := isConnectedReductive_baseChanged F l G hG
  have hc : (𝔅.datum l (baseChanged F l G) h).base.apartment.HasCommonApartments :=
    (h𝔅 l (baseChanged F l G) h).existenceOfBuilding.building.hasCommonApartments _
  exact GaloisTransport.building_transport hval _ hPl hLl hc σ (ρ σ) (hρ σ) y r Y

end Langlands.Endoscopy.Weighted.Facet
