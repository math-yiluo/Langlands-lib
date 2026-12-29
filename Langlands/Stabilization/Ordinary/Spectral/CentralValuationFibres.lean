import Langlands.Stabilization.Ordinary.Spectral.CentralOrbitSlice
import Langlands.Stabilization.Ordinary.Spectral.SourceHeightClasses
import Langlands.Representation.Plancherel.RationalNormKernelCentralCover

/-! # Compact fibres of the ordinary height on closed central subgroups -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

section Heights

variable {G B : Type*} [Group G] [TopologicalSpace G] [AddCommGroup B]
  (D : HeightChart G B) (C : Subgroup G)

/-- Restriction of the ambient height to a subgroup, keeping the origin. -/
def subgroupHeight : HeightChart C B where
  linear := D.linear.comp C.subtype.toAdditive
  origin := D.origin
  loc := D.loc.comp_continuous continuous_subtype_val

theorem compact_subgroupHeight_kernel
    (hc : IsCompact ((C : Set G) ∩ (D.kernel : Set G))) :
    IsCompact ((subgroupHeight D C).kernel : Set C) := by
  rw [Subtype.isCompact_iff]
  convert hc using 1
  ext g
  constructor
  · rintro ⟨c, h, rfl⟩
    exact ⟨c.property, h⟩
  · rintro ⟨h, hg⟩
    exact ⟨⟨g, h⟩, hg, rfl⟩

theorem compact_height_fibre [IsTopologicalGroup G]
    (hc : IsCompact ((C : Set G) ∩ (D.kernel : Set G))) (b : B) :
    IsCompact ((C : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}) := by
  by_cases he : ∃ z ∈ C, D.linear (Additive.ofMul z) = b
  · obtain ⟨z, hz, rfl⟩ := he
    convert hc.image (continuous_const.mul continuous_id : Continuous (fun g : G => z * g)) using 1
    ext g
    constructor
    · rintro ⟨hg, he⟩
      change D.linear (Additive.ofMul g) = D.linear (Additive.ofMul z) at he
      refine ⟨z⁻¹ * g, ⟨C.mul_mem (C.inv_mem hz) hg, ?_⟩, mul_inv_cancel_left _ _⟩
      change D.linear (Additive.ofMul (z⁻¹ * g)) = 0
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, he, neg_add_cancel]
    · rintro ⟨k, ⟨hk, hd⟩, rfl⟩
      refine ⟨C.mul_mem hz hk, ?_⟩
      change D.linear (Additive.ofMul k) = 0 at hd
      change D.linear (Additive.ofMul (z * k)) = D.linear (Additive.ofMul z)
      rw [ofMul_mul, map_add, hd, add_zero]
  · have h : (C : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg => he ⟨g, hg.1, hg.2⟩
    rw [h]
    exact isCompact_empty

end Heights

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (hM : IsConnectedReductive M)
  {C : Subgroup (rationalPoints M)} (hC : IsClosed (C : Set (rationalPoints M)))
  (hc : C ≤ Subgroup.center (rationalPoints M))

/-- The lattice basis does not change the common kernel of character norms. -/
theorem ordinaryChart_kernel :
    ((ordinaryChart hM).kernel : Set (rationalPoints M)) = rationalCommonNormKernel M := by
  ext g
  change valuationCoordinates M hM (Additive.ofMul (rationalValuationImageProjection M g)) = 0 ↔
    g ∈ rationalCommonNormKernel M
  rw [← rationalValuationImageProjection_ker, MonoidHom.mem_ker]
  exact (valuationCoordinates M hM).map_eq_zero_iff

include hC hc in
theorem compact_central_kernel :
    IsCompact ((C : Set (rationalPoints M)) ∩ ((ordinaryChart hM).kernel : Set _)) := by
  rw [ordinaryChart_kernel]
  refine (isCompact_rationalCommonNormKernel_inf_center M hM).of_isClosed_subset
    (hC.inter (by rw [← ordinaryChart_kernel hM]; exact (ordinaryChart hM).kernel.isClosed)) ?_
  exact fun _ h => ⟨h.2, hc h.1⟩

include hC hc in
theorem compact_central_valuation_fibre (b : valuationLattice M) :
    IsCompact ((C : Set (rationalPoints M)) ∩
      (fun g => (ordinaryChart hM).linear (Additive.ofMul g)) ⁻¹' {b}) :=
  compact_height_fibre _ _ (compact_central_kernel hM hC hc) b

include hC hc in
theorem compact_central_valuation_kernel :
    IsCompact ((subgroupHeight (ordinaryChart hM) C).kernel : Set C) :=
  compact_subgroupHeight_kernel _ _ (compact_central_kernel hM hC hc)

include hC hc in
/-- Any locally constant additive twist height in a torsion-free group is
trivial on those central points of the subgroup with zero ambient height. -/
theorem central_twist_vanishes {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ]
    (L : HeightChart C Λ) (k : C) (hk : (ordinaryChart hM).linear (Additive.ofMul k.val) = 0) :
    L.linear (Additive.ofMul k) = 0 :=
  zero_on_compact_height_kernel _ L (compact_central_valuation_kernel hM hC hc) k hk

/-- Fibre compactness in the original logarithmic coordinates for an
ordinary local source. -/
theorem compact_ordinary_source_fibre {X : SourceSpace F} (hα : X.α = Iso.refl X.G)
    {Z : Subgroup (rationalPoints X.G)} (hZ : IsClosed (Z : Set (rationalPoints X.G)))
    (hz : Z ≤ Subgroup.center (rationalPoints X.G)) (b : HeightImage X.α) :
    IsCompact ((Z : Set (rationalPoints X.G)) ∩
      (fun g => (twistedHeight X.α).linear (Additive.ofMul g)) ⁻¹' {b}) := by
  convert compact_central_valuation_fibre X.D.reductive hZ hz (ordinaryLogEquiv X.D.reductive hα b)
    using 1
  ext g
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    ← ordinaryLogEquiv_linear hα, EmbeddingLike.apply_eq_iff_eq]

end Langlands.Stabilization.Ordinary.Spectral
