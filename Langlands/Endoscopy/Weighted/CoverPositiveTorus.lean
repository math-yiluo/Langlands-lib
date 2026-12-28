import Langlands.Endoscopy.Weighted.CoverPositiveProduct
import Langlands.Endoscopy.Weighted.TorusOrders
import Langlands.Endoscopy.Weighted.TorusClassCount

/-! # Positive indices in torus coordinates -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel Topology

namespace Langlands.Endoscopy.Weighted
open GroupScheme CentralProjection CharZeroLocalField SimultaneousTransfer Plancherel
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] actualDescentPointTop descentPointGroup

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace CentralProjection.PositiveLevel
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {U : Subgroup G} {p : ℕ} (D : PositiveLevel p U)
  (f : G →* H) (hf : IsEmbedding f)

/-- Positive levels commute with topological group embeddings. -/
def map (hf : IsEmbedding f) : PositiveLevel p (U.map f) where
  level := D.level.map f
  mem y := by
    have he (x : G) : IsTopUnipotent p x ↔ IsTopUnipotent p (f x) := by
      unfold IsTopUnipotent
      rw [hf.tendsto_nhds_iff]
      simp only [Function.comp_def, map_pow, map_one]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,D.le hx,rfl⟩, (he x).mp (D.unipotent hx)⟩
    · rintro ⟨⟨x,hx,rfl⟩,hu⟩
      exact ⟨x, (D.mem x).mpr ⟨hx,(he x).mpr hu⟩, rfl⟩

theorem order_map : (D.map f hf).order = D.order :=
  Subgroup.relIndex_map_map_of_injective _ _ hf.injective

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
  (hT : IsTorus T.toGrp)

/-- The positive level underlying the order used for Lie orbital measures. -/
def torus : PositiveLevel (residueChar F) (rationalCommonNormKernel T.toGrp) where
  level := torusPositive T hT
  mem _ := ⟨fun h => ⟨(torusPositive_properties T hT).2.2.1 h, h⟩, fun h => h.2⟩

theorem torus_order : (torus T hT).order = LieSumData.compactOrder T hT := rfl

include hT in
theorem stabilizer_order {S : Subgroup G} (e : rationalPoints T.toGrp ≃ₜ* S)
    (K : Subgroup S) (hc : IsCompact (K : Set S))
    (hm : ∀ J : Subgroup S, IsCompact (J : Set S) → J ≤ K) :
    ∃ P : PositiveLevel (residueChar F) (K.map S.subtype),
      P.order = LieSumData.compactOrder T hT := by
  let g := S.subtype.comp e.toMonoidHom
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  have hK : (rationalCommonNormKernel T.toGrp).map e.toMonoidHom = K := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [TorusOrders.largest T hT e hc hm]
    refine ⟨?_, fun h => ⟨y,h,rfl⟩⟩
    rintro ⟨z,hz,he⟩
    exact (e.injective he) ▸ hz
  rw [← hK, Subgroup.map_map]
  exact ⟨(torus T hT).map g hg, (torus T hT).order_map g hg⟩

end CentralProjection.PositiveLevel

namespace RationalLie.CoverReduction
variable {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  (A : CoverReduction i M N)

/-- The central torus with its commutative group structure. -/
def centerTorus : CommGroupScheme (Spec (CommRingCat.of F)) :=
  { A.Z with comm := A.torus.isCommMonObj }

instance : IsAffine A.centerTorus.X.left := isAffine_of_isAffineHom A.Z.X.hom

variable {A} (B : A.PowerData)

include B in
theorem PowerData.center_maximal :
    A.O.integralPoints = rationalCommonNormKernel A.Z := by
  apply le_antisymm
  · exact compactSubgroup_le_rationalCommonNormKernel A.Z _ A.O.isCompact_integralPoints_localField
  · let K := rationalCommonNormKernel A.Z
    have hc := torusNormKernelCompactness F A.Z A.torus
    have : CompactSpace K := isCompact_iff_compactSpace.mp hc
    have := Subgroup.quotient_finite_of_isOpen (A.O.integralPoints.subgroupOf K)
      (Subgroup.subgroupOf_isOpen K _ A.O.isOpen_integralPoints_localField)
    have hn : A.O.integralPoints.relIndex K ≠ 0 :=
      Subgroup.index_ne_zero_of_finite (H := A.O.integralPoints.subgroupOf K)
    intro x hx
    obtain ⟨m,hm,_,he⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hn hx
    exact B.center_integral hm.ne' he.1

include B in
theorem PowerData.center_order :
    ∃ P : PositiveLevel (residueChar F) A.O.integralPoints,
      P.order = LieSumData.compactOrder A.centerTorus A.torus := by
  rw [B.center_maximal]
  exact ⟨PositiveLevel.torus A.centerTorus A.torus, rfl⟩

end RationalLie.CoverReduction
end Langlands.Endoscopy.Weighted
