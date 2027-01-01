import Langlands.Representation.RealReductive.CayleySignRotation
import Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne

/-! # The image of the simultaneous real root signs -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private lie_compactDirection_coroot_eq_zero from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyIterationRoots
open private adjoint_exp_smul_eq_self from
  Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
  {S : ParabolicPair R} {F : S.RelativeCorootFamily n} {s : Fin n → ZMod 2} {g : G}
set_option maxHeartbeats 2000000

/-- The correction preserves the action on the transformed Cartan. -/
theorem RealizesSigns.mul_rotation (hs : F.RealizesSigns s g) (i : Fin n) (x : ℝ) :
    F.RealizesSigns s (g * R.exp (x • (F.C i).compactDirection)) := by
  obtain ⟨t,ht⟩ := F.exists_relativeTransformedCartan
  have hd (j : Fin n) : (F.C j).compactDirection ∈ t := by simpa using ht.smul_direction j 1
  have he (Y : R.lieAlgebra) (hy : Y ∈ t) :
      R.adjoint (g * R.exp (x • (F.C i).compactDirection)) Y = R.adjoint g Y := by
    rw [map_mul,LinearEquiv.mul_apply,adjoint_exp_smul_eq_self R _ Y
      (lie_eq_zero_of_isCartanSubalgebra ht.1.1 (hd i) hy)]
  exact ⟨fun Z hz => (he Z ((ht.2 _).mpr ⟨Z,hz,0,by simp⟩)).trans (hs.1 Z hz),
    fun j => (he _ (hd j)).trans (hs.2 j)⟩

/-- One can fix any finite set of the original split coroots simultaneously. -/
theorem RealizesSigns.exists_compact_fixing (hs : F.RealizesSigns s g) (I : Finset (Fin n)) :
    ∃ k ∈ R.maximalCompact, F.RealizesSigns s k ∧
      ∀ i ∈ I, R.adjoint k ((F.C i).coroot : R.lieAlgebra) = (F.C i).coroot := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k,hk,h⟩ := hs.exists_compact
    exact ⟨k,hk,h,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨k,hk,h,hfix⟩ := ih
    obtain ⟨x,hx⟩ := h.exists_rotation i
    have he := R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem x
      (R.mem_realKAlgebra.mpr (congrArg Subtype.val (F.C i).daggerLie_compactDirection)))
    refine ⟨_,R.maximalCompact.mul_mem hk he,h.mul_rotation i x,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hx
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [map_mul,LinearEquiv.mul_apply,adjoint_exp_smul_eq_self R _ _
      (lie_compactDirection_coroot_eq_zero (F.C i) (F.C j) (F.commute hij)),hfix j hj]

/-- Decompose any element of the original Cartan into a kernel vector and split coroots. -/
theorem exists_kernel_add_coroots (F : S.RelativeCorootFamily n) (Y : F.h) :
    ∃ Z : F.h, (∀ j, (F.α j Z).re = 0) ∧ ∃ r : Fin n → ℝ,
      (Y : R.lieAlgebra) = (Z : R.lieAlgebra) + ∑ j, r j • ((F.C j).coroot : R.lieAlgebra) := by
  let r := fun j => (F.α j Y).re / 2
  let W := ∑ j, r j • (F.C j).coroot
  refine ⟨Y - W,fun i => ?_,r,?_⟩
  · unfold W
    rw [map_sub, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, (F.C i).coroot_value]
      unfold r
      ring
    · intro j _ hji
      rw [map_smul, F.root_coroot_eq_zero hji.symm, smul_zero]
    · simp
  · have he := congrArg F.h.incl.toLinearMap (sub_add_cancel Y W).symm
    rw [map_add] at he
    unfold W at he
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he

/-- Every ambient sign action comes from a point of the original compact Cartan part. -/
theorem RealizesSigns.exists_cartanCompactPart (hs : F.RealizesSigns s g) :
    ∃ b : R.cartanCompactPart F.h, F.RealizesSigns s ((b : R.zeroGroup) : G) := by
  obtain ⟨k,hk,h,hfix⟩ := hs.exists_compact_fixing Finset.univ
  let z : R.zeroGroup := ⟨k,R.maximalCompact_le_zeroGroup hk⟩
  have hz : z ∈ R.cartanSubgroup F.h := by
    intro Y hy
    change R.adjoint k Y = Y
    obtain ⟨Z,hZ,r,he⟩ := F.exists_kernel_add_coroots ⟨Y,hy⟩
    change Y = _ at he
    rw [he,map_add,h.1 Z hZ,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [map_smul,hfix j hj]
  exact ⟨⟨z,hz,hk⟩,h⟩

variable (F)

theorem mem_compactSigns_range_iff (s : Fin n → ZMod 2) :
    Multiplicative.ofAdd s ∈ F.compactSigns.range ↔ ∃ g, F.RealizesSigns s g := by
  constructor
  · rintro ⟨b,hb⟩
    have h := F.realizesSigns_compactSigns b
    rw [hb] at h
    exact ⟨_,h⟩
  · rintro ⟨g,hg⟩
    obtain ⟨b,hb⟩ := hg.exists_cartanCompactPart
    exact ⟨b,Multiplicative.toAdd.injective ((F.realizesSigns_compactSigns b).unique hb)⟩

/-- The binary subspace of sign changes coming from the compact Cartan part. -/
def signSpace : Subspace (ZMod 2) (Fin n → ZMod 2) :=
  AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup' F.compactSigns.range)

theorem mem_signSpace_iff (s : Fin n → ZMod 2) :
    s ∈ F.signSpace ↔ ∃ g, F.RealizesSigns s g := F.mem_compactSigns_range_iff s

theorem noSingleFlip_iff : (∀ i g, ¬ F.IsSingleFlip i g) ↔
    ∀ i, Pi.single i 1 ∉ F.signSpace := by
  simp only [F.mem_signSpace_iff, F.realizesSigns_single_iff, not_exists]

/-- For the coarser zero Levi the test on all compact Cartans through the
series vector can be made directly on the original Cartan subgroup. -/
theorem noRealizedSingularReflection_iff_signs (P : ParabolicPair R)
    (hp : S.IsCorootCoarsening F.hS F.α P) :
    P.zeroLevi.HasNoRealizedSingularReflection
      (((F.innerFamily P hp).X : P.zeroLevi.identityComponent.lieAlgebra) : A) ↔
    ∀ i, Pi.single i 1 ∉ F.signSpace := by
  rw [(F.innerFamily P hp).noRealizedSingularReflection_iff, ← F.noSingleFlip_iff]
  constructor
  · intro h i g hg
    obtain ⟨b,hb⟩ := ((F.realizesSigns_single_iff i g).mpr hg).exists_cartanCompactPart
    obtain ⟨m,_,hm⟩ := F.cartanCompactPart_mem_cartanComponents P hp.1 b
    change (m : G) = _ at hm
    apply h i m
    rw [F.innerFamily_isSingleFlip_iff,hm]
    exact (F.realizesSigns_single_iff _ _).mp hb
  · intro h i g hg
    exact h i g ((F.innerFamily_isSingleFlip_iff P hp i g).mp hg)

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
