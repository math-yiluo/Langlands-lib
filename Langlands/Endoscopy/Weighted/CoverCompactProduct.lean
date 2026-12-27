import Langlands.Endoscopy.Weighted.CoverProductMass
import Langlands.Analysis.Local.CompactOpenIndexHaarProof

/-! # Restriction of the covering product to a compact subgroup -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
namespace CentralProjection

variable {Z H G : Type*} [Group Z] [Group H] [Group G]

/-- The ratio of the kernel order to the index of the image. -/
def kernelIndexRatio (f : H →* G) : ℝ≥0 :=
  (Nat.card f.ker : ℝ≥0) / (f.range.index : ℝ≥0)

theorem kernelIndexRatio_pos (f : H →* G) (hk : Finite f.ker) (hi : f.range.index ≠ 0) :
    0 < kernelIndexRatio f :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))

theorem integralKernel_eq (f : Z × H →* G) (z : Z →* G) (j : H →* G)
    (hf : ∀ a b, f (a,b) = z a * j b) {W : Subgroup Z} {U : Subgroup G}
    (hu : W.map z ≤ U) :
    integralKernel f W (U.comap j) = f.ker ⊓ W.prod ⊤ := by
  refine le_antisymm (fun _ hx => ⟨hx.1, hx.2.1, trivial⟩) ?_
  rintro ⟨a,b⟩ ⟨hk, ha, _⟩
  have he := MonoidHom.mem_ker.mp hk
  rw [hf] at he
  refine ⟨hk, ha, ?_⟩
  change j b ∈ U
  rw [eq_inv_of_mul_eq_one_right he]
  exact U.inv_mem (hu ⟨a, ha, rfl⟩)

end CentralProjection

open GroupScheme CentralProjection SimultaneousTransfer
namespace RationalLie.CoverReduction

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  (A : CoverReduction i M N) {U : Subgroup (rationalPoints G)}
  (hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ U)

attribute [local instance] actualDescentPointTop descentPointGroup

set_option maxHeartbeats 1200000

/-- Use the central integral level and the full preimage of the given subgroup. -/
def compactProduct (hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ U) :
    A.O.integralPoints.prod (U.comap (rationalPoints.map i)) →* U :=
  (A.f.domRestrict _).codRestrict U fun p => by
    change A.f (p.val.1, p.val.2) ∈ U
    rw [A.prod]
    exact U.mul_mem (hu ⟨_, p.property.1, rfl⟩) p.property.2

theorem compactProduct_index :
    (A.compactProduct hu).range.index =
      productIndex A.f (rationalPoints.map i) A.O.integralPoints U := by
  have hr : (A.compactProduct hu).range =
      ((A.O.integralPoints.prod (U.comap (rationalPoints.map i))).map A.f).subgroupOf U := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨⟨p, hp⟩, Subtype.ext he⟩
  rw [hr]
  rfl

theorem compactProduct_ker
    (he : N.integralPoints = M.integralPoints.comap (rationalPoints.map i)) :
    Nat.card (A.compactProduct hu).ker =
      Nat.card (integralKernel A.f A.O.integralPoints N.integralPoints) := by
  have hk : A.O.integralPoints.map (rationalPoints.map A.z) ≤ M.integralPoints := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.iz.map_mem_integralPoints ha
  unfold compactProduct
  rw [MonoidHom.ker_codRestrict, MonoidHom.ker_domRestrict,
    ← Subgroup.card_map_of_injective (f := (A.O.integralPoints.prod
      (U.comap (rationalPoints.map i))).subtype) (Subgroup.subtype_injective _),
    Subgroup.subgroupOf_map_subtype, he, integralKernel_eq _ _ _ A.prod hk,
    ← integralKernel_eq _ _ _ A.prod hu]
  rfl

variable [LocallyOfFiniteType G.X.hom]

/-- The image contains the intersection with the first congruence subgroup. -/
theorem compactProduct_index_ne_zero (hc : IsCompact (U : Set (rationalPoints G))) :
    (A.compactProduct hu).range.index ≠ 0 := by
  let : IsAdicComplete 𝓂[F] 𝒪[F] := by
    let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  let L := A.g.data.first.toSubgroup
  have hl : L.subgroupOf U ≤ (A.compactProduct hu).range := by
    intro x hx
    obtain ⟨⟨a,b⟩, ⟨ha, _⟩, he⟩ := A.fibers.bijOn.surjOn (show x.val ∈ A.g.data.first from hx)
    have hw : a ∈ A.O.integralPoints := by
      rw [← A.zmodel.integral]
      exact A.zmodel.data.first_le ha
    have hb : rationalPoints.map i b ∈ U := by
      have hm : A.f (a,b) ∈ U := he.symm ▸ x.property
      rw [A.prod] at hm
      simpa only [inv_mul_cancel_left] using U.mul_mem (U.inv_mem (hu ⟨a,hw,rfl⟩)) hm
    exact ⟨⟨(a,b), hw, hb⟩, Subtype.ext he⟩
  have := Langlands.Haar.finiteIndex_subgroupOf_compact_open U L hc A.g.data.first.isOpen
  have := Subgroup.finiteIndex_of_le hl
  exact Subgroup.FiniteIndex.index_ne_zero

/-- Both terms of the projected mass are computed on one restricted homomorphism. -/
theorem compactProduct_mass (hN : IsReductive N.group)
    (he : N.integralPoints = M.integralPoints.comap (rationalPoints.map i))
    {B : Type*} [Group B] (q : rationalPoints G →* B) (hq : q.ker = (rationalPoints.map i).range)
    (hc : IsCompact (U : Set (rationalPoints G))) :
    Finite (A.compactProduct hu).ker ∧ (A.compactProduct hu).range.index ≠ 0 ∧
      projectedMass (M.integralPoints.map q) (U.map q) = kernelIndexRatio (A.compactProduct hu) := by
  obtain ⟨hk, hn⟩ := A.integral_index hN
  refine ⟨Nat.finite_of_card_ne_zero ?_, A.compactProduct_index_ne_zero hu hc, ?_⟩
  · rwa [A.compactProduct_ker hu he, ← hk]
  · rw [A.projected_mass hN he q hq hu, kernelIndexRatio, A.compactProduct_ker hu he,
      A.compactProduct_index hu]

end RationalLie.CoverReduction
end Langlands.Endoscopy.Weighted
