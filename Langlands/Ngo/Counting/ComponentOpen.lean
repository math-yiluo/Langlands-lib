import Langlands.Ngo.Counting.PicardPoints
import Langlands.Ngo.Counting.TwistedPoint
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # The open subgroup over the neutral Picard component -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj ENNReal

namespace Langlands.Ngo.Counting
set_option maxHeartbeats 1000000

universe u v

private theorem compact_of_finite_image {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] (f : G →* H) (B : Subgroup G)
    (h : f.ker ≤ B) (hc : IsCompact (f.ker : Set G)) [Finite (B.map f)] :
    IsCompact (B : Set G) := by
  have hr (y : B.map f) : ∃ b ∈ B, f b = y.val := y.property
  choose r hr hfr using hr
  have he : (B : Set G) = ⋃ y : B.map f, (fun x => r y * x) '' (f.ker : Set G) := by
    ext b
    constructor
    · intro hb
      let y : B.map f := ⟨f b, b, hb, rfl⟩
      refine Set.mem_iUnion.mpr ⟨y, (r y)⁻¹ * b, ?_, mul_inv_cancel_left _ _⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hfr]
      exact inv_mul_cancel _
    · intro hb
      obtain ⟨y, x, hx, rfl⟩ := Set.mem_iUnion.mp hb
      exact B.mul_mem (hr y) (h hx)
  rw [he]
  exact isCompact_iUnion fun y => hc.image (continuous_const.mul continuous_id)

variable {F : Type u} [Field F] [ValuativeRel F]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F J.toGrp)
  (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
  (σ : L ≃ₐ[F] L)
  (hσ : ∀ z : L, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
  {C : Type v} [Group C] (q : PicardPoints M L →* C)

local notation "R" => rationalPoints J.toGrp
local notation "s" => picardAut M L σ hσ
local notation "f" => MonoidHom.comp (picardClass M L) (rationalExtend F L J.toGrp)

theorem integralPoints_le_componentKernel : M.integralPoints ≤ (q.comp f).ker := by
  intro a ha
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
    (picardClass_extend_eq_one M L a).mpr ha, map_one]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

local instance : TopologicalSpace R := rationalPointTopology F J.X
local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F J.toGrp
local instance : MeasurableSpace R := borel _
local instance : BorelSpace R := ⟨rfl⟩

/-- Rational points whose image in the local Picard quotient has trivial component. -/
def componentOpen : OpenSubgroup R :=
  ⟨(q.comp f).ker, Subgroup.isOpen_mono (integralPoints_le_componentKernel M L q)
    (integralOpen M).isOpen⟩

variable (hfixed : ∀ z, σ z = z → z ∈ Set.range (algebraMap F L))
  (hlang : ∀ k ∈ (M.baseChangeValued L).integralPoints, ∃ d ∈ (M.baseChangeValued L).integralPoints,
    k * rationalConjugate F L J.toGrp σ d = d)

include hfixed hlang in
/-- The rational image in the Picard quotient consists of exactly the fixed
points in the kernel of the component map. -/
def componentImageEquiv : ((componentOpen M L q).toSubgroup.map f) ≃ FixedKernel q s :=
  Equiv.subtypeEquivRight fun p => by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, picardAut_extend M L σ hσ a⟩
    · rintro ⟨hq, hp⟩
      obtain ⟨a, rfl⟩ := (picardAut_fixed_iff M L σ hσ hfixed hlang p).mp hp
      exact ⟨a, hq, rfl⟩

include hfixed hlang in
theorem componentOpen_index :
    M.integralPoints.relIndex (componentOpen M L q).toSubgroup = Nat.card (FixedKernel q s) := by
  have he : M.integralPoints = (f).ker := by
    ext a
    exact (picardClass_extend_eq_one M L a).symm
  rw [he, Subgroup.relIndex_ker]
  exact Nat.card_congr (componentImageEquiv M L σ hσ q hfixed hlang)

variable [hf : Finite (FixedKernel q (picardAut M L σ hσ))]

include hfixed hlang hf in
theorem componentOpen_compact : IsCompact (componentOpen M L q : Set R) := by
  let := Finite.of_equiv _ (componentImageEquiv M L σ hσ q hfixed hlang).symm
  have he : (f).ker = M.integralPoints := by
    ext a
    exact picardClass_extend_eq_one M L a
  apply compact_of_finite_image f (componentOpen M L q).toSubgroup
  · rw [he]
    exact integralPoints_le_componentKernel M L q
  · rw [he]
    exact integralOpen_compact M

include hfixed hlang hf in
/-- The factor from fixed points of the neutral component changes the integral
volume to the volume of its inverse image. -/
theorem componentOpen_volume (dt : Measure R) [dt.IsMulLeftInvariant] :
    (Nat.card (FixedKernel q s) : ℝ) * dt.real (M.integralPoints : Set R) =
      dt.real (componentOpen M L q : Set R) := by
  have hm := Haar.relIndex_mul_measure dt (componentOpen M L q).toSubgroup M.integralPoints
    (componentOpen_compact M L σ hσ q hfixed hlang) (componentOpen M L q).isOpen
    (integralOpen M).isOpen (integralPoints_le_componentKernel M L q)
  rw [componentOpen_index M L σ hσ q hfixed hlang] at hm
  have hreal := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  exact hreal

end Langlands.Ngo.Counting
