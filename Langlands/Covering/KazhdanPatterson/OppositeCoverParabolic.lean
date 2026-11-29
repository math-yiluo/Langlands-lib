import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Group.GL.InverseTransposeIwahoriProof
import Langlands.Group.GL.OppositeBlockIntersection

/-! # The covered opposite parabolic and its genuine functors -/

noncomputable section

open CategoryTheory Filter
open scoped Pointwise Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape inverseTranspose inverseTranspose_involutive continuous_inverseTranspose)
open ClosedSemidirect (Triple trivialRadicalCharacter)

universe uF uE uV

section Opposite

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {r : ℕ} (B : BlockShape r)

/-- Inverse transpose identifies the upper and opposite block radicals. -/
def oppositeBlockRadicalEquiv : B.unipotentSubgroup F ≃ₜ* B.oppositeUnipotentSubgroup F where
  toFun u := ⟨inverseTranspose r F u.val, (B.inverseTranspose_mem_oppositeUnipotentSubgroup_iff F u.val).mpr u.property⟩
  invFun u := ⟨inverseTranspose r F u.val, (B.inverseTranspose_mem_unipotentSubgroup_iff F u.val).mpr u.property⟩
  left_inv u := Subtype.ext (inverseTranspose_involutive r F u.val)
  right_inv u := Subtype.ext (inverseTranspose_involutive r F u.val)
  map_mul' u v := Subtype.ext (map_mul (inverseTranspose r F) u.val v.val)
  continuous_toFun := ((continuous_inverseTranspose r F).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_inverseTranspose r F).comp continuous_subtype_val).subtype_mk _

variable (e : ℕ) (he : (e : F) ≠ 0)

/-- The power homeomorphism transported to the opposite block radical. -/
def oppositeBlockPowerHomeomorph : B.oppositeUnipotentSubgroup F ≃ₜ B.oppositeUnipotentSubgroup F :=
  let j := oppositeBlockRadicalEquiv B (F := F)
  j.symm.toHomeomorph.trans ((blockUnipotentPowerHomeomorph e he B).trans j.toHomeomorph)

@[simp]
theorem oppositeBlockPowerHomeomorph_apply (u : B.oppositeUnipotentSubgroup F) :
    oppositeBlockPowerHomeomorph B e he u = u ^ e := by
  let j := oppositeBlockRadicalEquiv B (F := F)
  change j (j.symm u ^ e) = u ^ e
  rw [map_pow, j.apply_symm_apply]

include he in
theorem powerMapOpenAtOne_oppositeBlockUnipotent : PowerMapOpenAtOne (B.oppositeUnipotentSubgroup F) e := by
  have h := (oppositeBlockPowerHomeomorph B e he).map_nhds_eq (1 : B.oppositeUnipotentSubgroup F)
  rw [funext (oppositeBlockPowerHomeomorph_apply B e he)] at h
  simpa only [PowerMapOpenAtOne, one_pow] using h

variable {E : Type uE} [Group E] {q : E →* GeneralLinear r F}
  (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include he hq hc hk in
/-- The unique lift of the opposite block radical through the central projection. -/
@[instance_reducible]
def oppositeBlockUnipotentSplitting : Unique {s : B.oppositeUnipotentSubgroup F →* E // ∀ u, q (s u) = u.val} := by
  let : Group.IsNilpotent (GeneralLinear.upperUnipotent r F) := GeneralLinear.upperUnipotent_isNilpotent r F
  let : Group.IsNilpotent (B.unipotentSubgroup F) :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe B.unipotentSubgroup_le_upperUnipotent)).mp inferInstance
  let : Group.IsNilpotent (B.oppositeUnipotentSubgroup F) :=
    (Group.isNilpotent_congr (oppositeBlockRadicalEquiv B (F := F)).toMulEquiv).mp inferInstance
  apply subgroupPowerSplitting _ e q hq _ hc hk
  rw [← funext (oppositeBlockPowerHomeomorph_apply B e he)]
  exact (oppositeBlockPowerHomeomorph B e he).bijective

variable (D : LocalSplitData q)

/-- The opposite radical section is continuous in the topology given by the local splitting. -/
theorem continuous_oppositeBlockUnipotentSplitting :
    @Continuous (B.oppositeUnipotentSubgroup F) E _ D.topology
      (oppositeBlockUnipotentSplitting B e he hq hc hk).default.val :=
  D.continuous_lift_of_powerMapOpenAtOne (powerMapOpenAtOne_oppositeBlockUnipotent B e he) hc hk
    (B.oppositeUnipotentSubgroup F).subtype continuous_subtype_val _
      (oppositeBlockUnipotentSplitting B e he hq hc hk).default.property

variable [T2Space F]

/-- The opposite block parabolic with its common Levi and opposite radical. -/
def oppositeBlockParabolicTriple : Triple (GeneralLinear r F) where
  M := B.leviSubgroup F
  U := B.oppositeUnipotentSubgroup F
  P := B.oppositeParabolic F
  closed_M := B.isClosed_leviSubgroup F
  closed_U := B.isClosed_oppositeUnipotentSubgroup F
  closed_P := B.isClosed_oppositeParabolic F
  normalizes := B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F
  intersection := by
    apply le_antisymm _ bot_le
    rintro g ⟨⟨m, rfl⟩, u, hu, heq⟩
    have heqP : u = B.oppositeLeviInParabolic F m := Subtype.ext heq
    have hm : m = 1 := by
      change B.oppositeLeviProjection F u = 1 at hu
      simpa only [heqP, B.oppositeLeviProjection_section] using hu
    change B.leviEmbedding F m = 1
    rw [hm, map_one]
  product_eq := by
    rw [Subgroup.set_mul_normalizer_comm _ _ (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F)]
    ext g
    constructor
    · intro hg
      let p : B.oppositeParabolic F := ⟨g, hg⟩
      let u := B.oppositeUnipotentPart F p
      let m := B.oppositeLeviProjection F p
      exact ⟨u.val.val, ⟨u.val, u.property, rfl⟩, B.leviEmbedding F m, ⟨m, rfl⟩,
        congrArg Subtype.val ((B.oppositeDecomposition F).symm_apply_apply p)⟩
    · rintro ⟨u, hu, m, hm, rfl⟩
      exact (B.oppositeParabolic F).mul_mem (B.oppositeUnipotentSubgroup_le_oppositeParabolic F hu)
        (B.leviSubgroup_le_oppositeParabolic F hm)

/-- The covered opposite parabolic for the topology coming from the open local splitting. -/
def oppositeBlockCoverParabolicTriple : @Triple E _ D.topology := by
  letI : TopologicalSpace E := D.topology
  letI : T2Space E := D.t2Space
  let s := (oppositeBlockUnipotentSplitting B e he hq hc hk).default
  have hpow : Function.Surjective (fun u : B.oppositeUnipotentSubgroup F => u ^ e) := by
    rw [← funext (oppositeBlockPowerHomeomorph_apply B e he)]
    exact (oppositeBlockPowerHomeomorph B e he).surjective
  exact (oppositeBlockParabolicTriple B).centralLift q s.val s.property e hpow hc hk D.continuous_projection
    (continuous_oppositeBlockUnipotentSplitting B e he hq hc hk D)

end Opposite

section Cover

open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- The opposite parabolic triple for a local Kazhdan–Patterson cover. -/
def kpOppositeParabolicTriple : @Triple σ.Extension _ D.topology := by
  let : T2Space F := LocalFieldTopology.t2Space F
  exact oppositeBlockCoverParabolicTriple B n hn (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) D

/-- Normalized genuine smooth induction along the opposite parabolic. -/
def kpOppositeNormalizedInduction :
    KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B ⥤
      KPGenuineSmoothRep.{max uF uV, uF} σ D.topology ε := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpOppositeParabolicTriple σ D hn B
  exact genuineNormalizedInduction T (inl σ) ε (fun a => (leviCoefficientInclusion σ B a).property)
    σ.inl_mem_center (trivialRadicalCharacter T)

/-- The normalized Jacquet module for the opposite radical. -/
def kpOppositeNormalizedJacquet :
    KPGenuineSmoothRep.{uV, uF} σ D.topology ε ⥤ KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpOppositeParabolicTriple σ D hn B
  exact genuineNormalizedLocalization T (inl σ) ε (fun a => (leviCoefficientInclusion σ B a).property)
    σ.inl_mem_center (trivialRadicalCharacter T)

end Cover
end Langlands.KazhdanPatterson
