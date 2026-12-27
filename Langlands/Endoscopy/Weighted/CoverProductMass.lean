import Langlands.Endoscopy.Weighted.CoverProductIndex
import Langlands.Endoscopy.Weighted.CoverIntrinsicMass
import Langlands.Endoscopy.Weighted.CoverNormalization

/-! # A kernel and a torus index for the projected mass -/

noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace Langlands.Endoscopy.Weighted
open scoped NNReal

namespace CentralProjection

section Groups

variable {G Z H A : Type*} [Group G] [Group Z] [Group H] [Group A]

/-- The defect of the product on a subgroup containing the central level.
The second factor is taken with the full inverse image of that subgroup. -/
def productIndex (f : Z × H →* G) (j : H →* G) (W : Subgroup Z) (K : Subgroup G) : ℕ :=
  ((W.prod (K.comap j)).map f).relIndex K

theorem productIndex_eq_projected (f : Z × H →* G) (z : Z →* G) (j : H →* G)
    (hf : ∀ a b, f (a,b) = z a * j b) (q : G →* A) (hq : q.ker = j.range)
    {W : Subgroup Z} {K : Subgroup G} (hz : W.map z ≤ K) :
    productIndex f j W K = (W.map (q.comp z)).relIndex (K.map q) := by
  have he : (W.map (q.comp z)).comap q ⊓ K = (W.prod (K.comap j)).map f := by
    ext x
    constructor
    · rintro ⟨⟨a, ha, he⟩, hx⟩
      change q (z a) = q x at he
      have hm : (z a)⁻¹ * x ∈ j.range := by
        rw [← hq, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
      obtain ⟨b, hb⟩ := hm
      have hj : j b ∈ K := hb.symm ▸ K.mul_mem (K.inv_mem (hz ⟨a, ha, rfl⟩)) hx
      exact ⟨(a,b), ⟨ha, hj⟩, by rw [hf, hb, mul_inv_cancel_left]⟩
    · rintro ⟨⟨a,b⟩, ⟨ha, hb⟩, rfl⟩
      have hn : q (j b) = 1 := MonoidHom.mem_ker.mp (by rw [hq]; exact ⟨b, rfl⟩)
      rw [hf]
      exact ⟨⟨a, ha, by rw [map_mul, hn, mul_one]; rfl⟩, K.mul_mem (hz ⟨a, ha, rfl⟩) hb⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right, he]
  rfl

theorem projectedMass_eq_productIndex (f : Z × H →* G) (z : Z →* G) (j : H →* G)
    (hf : ∀ a b, f (a,b) = z a * j b) (q : G →* A) (hq : q.ker = j.range)
    {W : Subgroup Z} {K U : Subgroup G} (hk : W.map z ≤ K) (hu : W.map z ≤ U)
    (hn : productIndex f j W K ≠ 0) :
    projectedMass (K.map q) (U.map q) =
      (productIndex f j W K : ℝ≥0) / (productIndex f j W U : ℝ≥0) := by
  rw [productIndex_eq_projected f z j hf q hq hk] at hn
  rw [productIndex_eq_projected f z j hf q hq hk, productIndex_eq_projected f z j hf q hq hu]
  have h := projectedMass_of_level (n := 1) (Subgroup.map_mono (f := q) hu)
    (Subgroup.map_mono hk) (by rwa [one_mul, Subgroup.map_map])
  simpa only [one_mul, mul_one, Subgroup.map_map, projectedMass, inv_div] using
    congrArg Inv.inv h.symm

end Groups

theorem SmoothReduction.finite_residue {R D : Type u} {G : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group D]
    (g : SmoothReduction I G D) : Finite D := by
  have : CompactSpace g.integral.toSubgroup := isCompact_iff_compactSpace.mp g.compact
  have := Subgroup.quotient_finite_of_isOpen (g.first.toSubgroup.subgroupOf g.integral.toSubgroup)
    (Subgroup.subgroupOf_isOpen _ _ g.first.isOpen)
  apply Nat.finite_of_card_ne_zero
  rw [← g.first_relIndex, Subgroup.relIndex]
  exact Subgroup.index_ne_zero_of_finite

end CentralProjection

open GroupScheme CentralProjection SimultaneousTransfer
open scoped ValuativeRel CategoryTheory.MonObj

namespace RationalLie.CoverReduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  (A : CoverReduction i M N)

attribute [local instance] actualDescentPointTop descentPointGroup
local instance residueFinite : Fintype 𝓀[F] := Fintype.ofFinite _

set_option maxHeartbeats 1200000

theorem integral_index (hN : IsReductive N.group) :
    ((A.O.integralPoints.prod N.integralPoints).map A.f).relIndex M.integralPoints =
      Nat.card (integralKernel A.f A.O.integralPoints N.integralPoints) ∧
    ((A.O.integralPoints.prod N.integralPoints).map A.f).relIndex M.integralPoints ≠ 0 := by
  let : IsAdicComplete 𝓂[F] 𝒪[F] := by
    let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  let hz : IsConnectedReductive A.O.specialFibre :=
    A.reductive.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  let hh : IsConnectedReductive N.specialFibre :=
    hN.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  let := hz.smooth
  let := hz.connectedSpace
  let := hh.smooth
  let := hh.connectedSpace
  have := A.g.data.finite_residue
  rw [← A.zmodel.integral, ← A.h.integral, ← A.g.integral]
  refine A.fibers.integral_index ?_ (residueCount _ _ _ _ _ A.iso)
  rw [A.zmodel.integral, A.h.integral, A.g.integral]
  rintro _ ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
  rw [A.prod]
  exact M.integralPoints.mul_mem (A.iz.map_mem_integralPoints ha) (A.ih.map_mem_integralPoints hb)

/-- Replacing the common central level by the integral product identifies the
numerator of the projected mass with the order of the integral kernel. -/
theorem projected_mass (hN : IsReductive N.group)
    (he : N.integralPoints = M.integralPoints.comap (rationalPoints.map i))
    {B : Type*} [Group B] (q : rationalPoints G →* B) (hq : q.ker = (rationalPoints.map i).range)
    {U : Subgroup (rationalPoints G)} (hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ U) :
    projectedMass (M.integralPoints.map q) (U.map q) =
      (Nat.card (integralKernel A.f A.O.integralPoints N.integralPoints) : ℝ≥0) /
        (productIndex A.f (rationalPoints.map i) A.O.integralPoints U : ℝ≥0) := by
  have hk : A.O.integralPoints.map (rationalPoints.map A.z) ≤ M.integralPoints := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.iz.map_mem_integralPoints ha
  obtain ⟨hc, hn⟩ := A.integral_index hN
  rw [projectedMass_eq_productIndex _ _ _ A.prod q hq hk hu
    (by unfold productIndex; rwa [← he]), ← hc]
  unfold productIndex
  rw [← he]

end RationalLie.CoverReduction
end Langlands.Endoscopy.Weighted
