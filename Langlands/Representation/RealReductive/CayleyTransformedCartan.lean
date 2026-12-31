import Langlands.Representation.RealReductive.CayleySingularRoots
import Langlands.Representation.RealReductive.CayleyCorootFamily
import Langlands.Representation.RealReductive.CayleyRankOneCartan
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.RealCartanInverseCayleyIterationRoots

/-! # The singular roots of a full inverse Cayley transform -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.CorootFamily
open RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} (F : R.CorootFamily n)
  {t : LieSubalgebra ℝ R.lieAlgebra}
set_option maxHeartbeats 2400000

/-- The compact Cartan obtained by replacing the split coroots with their
compact directions, keeping the common kernel. -/
def IsTransformedCartan (t : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  R.IsCompactCartan t ∧ ∀ Y : R.lieAlgebra, Y ∈ t ↔
    ∃ Z : F.h, (∀ i, (F.α i Z).re = 0) ∧ ∃ r : Fin n → ℝ,
      Y = (Z : R.lieAlgebra) + ∑ i, r i • (F.C i).compactDirection

theorem exists_transformedCartan : ∃ t, F.IsTransformedCartan t := by
  obtain ⟨t,ht,hm,_,he⟩ := exists_iteratedInverseCayleyCartan n F.hh F.α F.C F.hr F.ho
  refine ⟨t,ht.isCompactCartan_iff_inf_pSpace_eq_bot.mpr (Submodule.finrank_eq_zero.mp ?_),hm⟩
  rw [F.hd] at he
  omega

variable {F}
namespace IsTransformedCartan
variable (ht : F.IsTransformedCartan t)
include ht

theorem mem_X : (F.X : R.lieAlgebra) ∈ t :=
  (ht.2 _).mpr ⟨F.X,fun i => cartanRoot_re_eq_zero_of_mem_realKAlgebra F.hh
    (F.hr i).1 F.X F.hx,0,by simp⟩

theorem mem_direction (i : Fin n) : (F.C i).compactDirection ∈ t := by
  refine (ht.2 _).mpr ⟨0,by simp,fun j => if j = i then 1 else 0,?_⟩
  simp [ite_smul]

theorem transformedRoot (i : Fin n) :
    R.IsCartanRoot t ((F.C i).iteratedInverseCayleyRoot t) :=
  (iteratedInverseCayleyRoot_isNoncompact F.C (fun _ _ hij => F.commute hij)
    F.hh ht.1.isThetaStableCartan ht.2 i).1.1.1

theorem transformedRoot_X (i : Fin n) :
    (F.C i).iteratedInverseCayleyRoot t ⟨F.X,ht.mem_X⟩ = 0 := by
  rw [iteratedInverseCayleyRoot_apply F.C (fun _ _ hij => F.commute hij) F.hh.1 i
    ⟨F.X,ht.mem_X⟩ F.X 0 (by simp)]
  simp

theorem transformedRoot_direction (i j : Fin n) :
    ((F.C j).iteratedInverseCayleyRoot t ⟨_,ht.mem_direction i⟩).im = if j = i then 2 else 0 := by
  rw [iteratedInverseCayleyRoot_apply F.C (fun _ _ hij => F.commute hij) F.hh.1 j
    ⟨_,ht.mem_direction i⟩ 0 (fun k => if k = i then 1 else 0) (by simp [ite_smul])]
  by_cases he : j = i <;> simp [he,Complex.mul_im]

/-- Every root vanishing at the original vector is one of the explicit
noncompact imaginary roots of the transformed triples, up to sign. -/
theorem cover (β : t →ₗ[ℝ] ℂ) (hb : R.IsCartanRoot t β) (hz : β ⟨F.X,ht.mem_X⟩ = 0) :
    ∃ i, β = (F.C i).iteratedInverseCayleyRoot t ∨ β = -(F.C i).iteratedInverseCayleyRoot t :=
  cover_singularCartanRoots_of_eq F.hh ht.1.isThetaStableCartan F.X ⟨F.X,ht.mem_X⟩ rfl
    F.α (fun i => (F.C i).iteratedInverseCayleyRoot t) F.hcov ht.transformedRoot
    ht.transformedRoot_X (fun i => ⟨⟨_,ht.mem_direction i⟩,ht.transformedRoot_direction i⟩) β hb hz

/-- Reflection changes the sign of just one compact coordinate. -/
theorem reflection_apply (i : Fin n) (Y : t) (Z : F.h) (r : Fin n → ℝ)
    (he : (Y : R.lieAlgebra) = (Z : R.lieAlgebra) + ∑ j, r j • (F.C j).compactDirection) :
    (R.rootReflection t ((F.C i).iteratedInverseCayleyRoot t) Y : R.lieAlgebra) =
      (Y : R.lieAlgebra) - (2 * r i) • (F.C i).compactDirection := by
  let β := (F.C i).iteratedInverseCayleyRoot t
  let U := (2 : ℝ)⁻¹ • ((F.C i).coroot : R.lieAlgebra)
  let d := R.lieAlgebraTraceForm U U
  obtain ⟨_,T,hUV,hT,hL,hb⟩ := iteratedInverseCayleyRoot_isNoncompact F.C
    (fun _ _ hij => F.commute hij) F.hh ht.1.isThetaStableCartan ht.2 i
  have hs : T = d • R.corootVector t β := Subtype.ext (hb.symm.trans hUV.2.2.2.2)
  have hd : d * (β (R.corootVector t β)).im = 1 := by
    change (β T).im = 1 at hT
    rw [hs,map_smul] at hT
    simpa only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] using hT
  have hz : (β (R.corootVector t β)).im ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hy : (β Y).im = 2 * r i := by
    unfold β
    rw [iteratedInverseCayleyRoot_apply F.C (fun _ _ hij => F.commute hij) F.hh.1 i Y Z r he]
    simp [Complex.mul_im]
  have hdiv : 2 / (β (R.corootVector t β)).im = 2 * d := by
    apply (div_eq_iff hz).mpr
    rw [mul_assoc,hd,mul_one]
  change (R.rootReflection t β Y : R.lieAlgebra) = _
  rw [R.rootReflection_apply,hy,hdiv,mul_right_comm (2 : ℝ) d (2 * r i),mul_smul,← hs]
  change (Y : R.lieAlgebra) - (2 * (2 * r i)) • (T : R.lieAlgebra) = _
  rw [hL,smul_smul,show 2 * (2 * r i) * (2 : ℝ)⁻¹ = 2 * r i by ring]
end IsTransformedCartan
end Langlands.RealReductive.RealReductiveGroup.CorootFamily
