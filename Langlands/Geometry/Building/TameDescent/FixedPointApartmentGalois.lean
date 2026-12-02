import Langlands.Geometry.Building.TameDescent.FiniteGroupDescentAuxiliary
import Langlands.Geometry.Building.IntegerValuationVertexFixedLocus
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.AffineFacetFiniteVertices
import Langlands.Geometry.Building.MaximalUnramifiedAffineWeylProof

/-! # Galois equivariance of the fixed-point map -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.MaximalUnramified

section Uniqueness

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField k)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {BG : BuildingData k G} {BH : BuildingData k H} {φ : G ⟶ H}
  {Θ : Type u} [Group Θ] {ρ : Θ →* Equiv.Perm BH.ReducedBuilding}

set_option maxHeartbeats 1000000 in
/-- Equivariance, the image, and affine chart formulas determine the fixed-point map. -/
theorem IsFixedPointEmbedding.eq_of_affineCharts
    {emb emb' : BG.ReducedBuilding → BH.ReducedBuilding}
    (he : IsFixedPointEmbedding BG BH φ ρ emb)
    (hEq : ∀ (g : rationalPoints G) x, emb' (g • x) = rationalPoints.map φ g • emb' x)
    (hRange : Set.range emb' ⊆ Set.range emb)
    (hAff : ∀ g : rationalPoints G, ∃ (h : rationalPoints H)
      (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      ∀ x, emb' (BG.translatedApartmentMap g x) = BH.translatedApartmentMap h (a x)) :
    emb' = emb := by
  have hvertex {x : BG.ReducedBuilding} (hx : BG.IsVertex x) : emb' x = emb x := by
    obtain ⟨y, hy⟩ := hRange (show emb' x ∈ Set.range emb' from ⟨x, rfl⟩)
    have hyx : y = x := by
      apply vertex_fixed_of_commonApartments commonApartments k G BG hx y
      intro g hg
      apply he.injective
      rw [he.equivariant, hy, ← hEq, (BG.mem_oneStabilizer.mp hg).2]
    rw [← hy, hyx]
  funext z
  obtain ⟨g, x, rfl⟩ := BG.exists_smul_apartmentMap z
  obtain ⟨h, -, a, -, ha, -⟩ := he.apartments g
  obtain ⟨h', a', ha'⟩ := hAff g
  let P (p : BG.Apartment) : Prop :=
    emb' (BG.translatedApartmentMap g p) = emb (BG.translatedApartmentMap g p)
  have hline (p q : BG.Apartment) (hp : P p) (hq : P q)
      {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : P (AffineMap.lineMap p q t) := by
    have hpoint (r : BG.Apartment) (hr : P r) :
        (h⁻¹ * h') • BH.apartmentMap (a' r) = BH.apartmentMap (a r) := by
      change emb' (BG.translatedApartmentMap g r) = emb (BG.translatedApartmentMap g r) at hr
      rw [ha', ha] at hr
      change h' • BH.apartmentMap (a' r) = h • BH.apartmentMap (a r) at hr
      rw [mul_smul, hr, inv_smul_smul]
    have hs := BH.apartment.smul_apartmentMap_lineMap_of_two_eq BH.isConnectedReductive
      BH.isMaximalSplitTorus (h⁻¹ * h') (a' p) (a' q) (a p) (a q)
      (hpoint p hp) (hpoint q hq) ht₀ ht₁
    change emb' (BG.translatedApartmentMap g (AffineMap.lineMap p q t)) =
      emb (BG.translatedApartmentMap g (AffineMap.lineMap p q t))
    rw [ha', ha, AffineMap.apply_lineMap, AffineMap.apply_lineMap]
    change h' • BH.apartment.apartmentMap (AffineMap.lineMap (a' p) (a' q) t) =
      h • BH.apartment.apartmentMap (AffineMap.lineMap (a p) (a q) t)
    rw [← hs, ← mul_smul, mul_inv_cancel_left]
  let : Smooth G.X.hom := BG.isConnectedReductive.smooth
  let : Fintype (relativeRoots BG.i) :=
    (BG.isMaximalSplitTorus.1.1.finite_relativeRoots BG.i).fintype
  let := RootTranslationMetric.normedAddCommGroup BG.i
  let := RootTranslationMetric.normedSpace BG.i
  have := RootTranslationMetric.finiteDimensional BG.i
  let e : TranslationSpace BG.i ≃ᵃ[ℝ] BG.Apartment := AffineEquiv.vaddConst ℝ x
  have hΨ := (BG.isAffineRootSystemWithRankZero_affineRoots (exists_order_eq_one k)).transport e.symm
  let vertices := AffineRootSystem.facetClosureVertexFinset hΨ (e.symm x)
  have hx : e.symm x ∈ convexHull ℝ (vertices : Set (TranslationSpace BG.i)) := by
    change e.symm x ∈ convexHull ℝ
      (↑(AffineRootSystem.facetClosureVertexFinset hΨ (e.symm x)) : Set (TranslationSpace BG.i))
    rw [AffineRootSystem.convexHull_facetClosureVertexFinset]
    exact AffineRootSystem.mem_facetClosure_self _ _
  have hconvex : Convex ℝ {v : TranslationSpace BG.i | P (e v)} := by
    rw [convex_iff_segment_subset]
    intro p hp q hq w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hw
    change P (e (AffineMap.lineMap p q t))
    rw [e.apply_lineMap]
    exact hline _ _ hp hq ht₀ ht₁
  have hsub : (vertices : Set (TranslationSpace BG.i)) ⊆ {v | P (e v)} := by
    intro v hv
    change v ∈ AffineRootSystem.facetClosureVertexFinset hΨ (e.symm x) at hv
    rw [AffineRootSystem.mem_facetClosureVertexFinset] at hv
    have hver : AffineRootSystem.IsVertex BG.affineRoots (e v) := by
      rw [← AffineRootSystem.isVertex_transportedRoots_iff e.symm BG.affineRoots (e v),
        e.symm_apply_apply]
      exact hv.2
    exact hvertex (IntegerValuationBuildingData.IsVertex.smul BG (BG.isVertex_apartmentMap hver) g)
  have hx' : P (e (e.symm x)) := convexHull_min hsub hconvex hx
  rw [e.apply_symm_apply] at hx'
  exact hx'

end Uniqueness

section Descent

open CategoryTheory.Limits

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

local notation "K" => inertiaFixedField k
local notation "b" => algebraBaseMap k K
local notation "B" => GroupScheme.baseChange b

private instance (U : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom U.X.hom] :
    IsAffineHom (baseChanged k K U).X.hom := by
  change IsAffineHom (pullback.snd U.X.hom b)
  infer_instance

private theorem action_apply_inv {U X : Type*} [Group U] (p : U →* Equiv.Perm X)
    (σ : U) (x : X) : p σ (p σ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

set_option maxHeartbeats 1000000 in
/-- The fixed-point map intertwines coefficient actions that are affine on the
reference apartments and commute with the finite-group action on the target. -/
theorem fixedPointEmbedding_galoisEquivariant
    {BG : BuildingData k (baseChanged k K G)} {BH : BuildingData k (baseChanged k K H)}
    (ΓG : SemilinearApartmentData BG) (ΓH : SemilinearApartmentData BH)
    (hΓG : ∀ σ, ∃ a : BG.Apartment ≃ᵃ[ℝ] BG.Apartment, ∀ x, ΓG.apartment σ x = a x)
    (hΓH : ∀ σ, ∃ a : BH.Apartment ≃ᵃ[ℝ] BH.Apartment, ∀ x, ΓH.apartment σ x = a x)
    {Θ : Type u} [Group Θ] (φ : G ⟶ H)
    (ρ : Θ →* Equiv.Perm BH.ReducedBuilding)
    (hρΓ : ∀ t σ y, ρ t (ΓH.action σ y) = ΓH.action σ (ρ t y))
    (emb : BG.ReducedBuilding → BH.ReducedBuilding)
    (he : IsFixedPointEmbedding BG BH ((B).map φ) ρ emb) :
    ∀ σ x, emb (ΓG.action σ x) = ΓH.action σ (emb x) := by
  intro σ x
  let emb' (z : BG.ReducedBuilding) := ΓH.action σ (emb (ΓG.action σ⁻¹ z))
  have hEquiv (g : rationalPoints (baseChanged k K G)) (z : BG.ReducedBuilding) :
      emb' (g • z) = rationalPoints.map ((B).map φ) g • emb' z := by
    change ΓH.action σ (emb (ΓG.action σ⁻¹ (g • z))) = _
    rw [ΓG.action_smul, he.equivariant, ΓH.action_smul,
      rationalConjugate_map, ← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]
  have hRange : Set.range emb' ⊆ Set.range emb := by
    rintro _ ⟨z, rfl⟩
    rw [he.range_eq]
    intro t
    have hf : emb (ΓG.action σ⁻¹ z) ∈ Set.range emb := ⟨_, rfl⟩
    rw [he.range_eq] at hf
    change ρ t (ΓH.action σ (emb (ΓG.action σ⁻¹ z))) = _
    rw [hρΓ, hf t]
  have hAff (g : rationalPoints (baseChanged k K G)) :
      ∃ (h : rationalPoints (baseChanged k K H)) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
        ∀ z, emb' (BG.translatedApartmentMap g z) = BH.translatedApartmentMap h (a z) := by
    obtain ⟨h, -, a, -, ha, -⟩ := he.apartments (rationalConjugate k K G σ⁻¹ g)
    obtain ⟨aG, haG⟩ := hΓG σ⁻¹
    obtain ⟨aH, haH⟩ := hΓH σ
    refine ⟨rationalConjugate k K H σ h, aH.toAffineMap.comp (a.comp aG.toAffineMap), ?_⟩
    intro z
    change ΓH.action σ (emb (ΓG.action σ⁻¹ (g • BG.apartmentMap z))) =
      rationalConjugate k K H σ h • BH.apartmentMap (aH (a (aG z)))
    rw [ΓG.action_smul, ΓG.action_apartmentMap, haG]
    change ΓH.action σ (emb (BG.translatedApartmentMap
      (rationalConjugate k K G σ⁻¹ g) (aG z))) = _
    rw [ha]
    change ΓH.action σ (h • BH.apartmentMap (a (aG z))) = _
    rw [ΓH.action_smul, ΓH.action_apartmentMap, haH]
  have hx := congrFun (he.eq_of_affineCharts hEquiv hRange hAff) (ΓG.action σ x)
  change ΓH.action σ (emb (ΓG.action σ⁻¹ (ΓG.action σ x))) = emb (ΓG.action σ x) at hx
  rw [show ΓG.action σ⁻¹ (ΓG.action σ x) = x by
    simpa only [inv_inv] using action_apply_inv ΓG.action σ⁻¹ x] at hx
  exact hx.symm

end Descent

end Langlands.Geometry.Building.MaximalUnramified
