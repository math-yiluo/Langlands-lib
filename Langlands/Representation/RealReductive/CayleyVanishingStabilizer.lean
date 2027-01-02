import Langlands.Representation.RealReductive.CayleyVanishingChamber
import Langlands.Representation.RealReductive.CayleyReflectionCount
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof

/-! # Normalizer actions fixing the series and split test vectors -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} {S : ParabolicPair R}
set_option maxHeartbeats 2000000


namespace RelativeCorootFamily.ActsByCorootReflections
variable {F : S.RelativeCorootFamily n} {I : Finset (Fin n)} {g : G}

theorem normalizes_cartan (hg : F.ActsByCorootReflections I g) : R.conjSubalgebra g F.h = F.h := by
  apply conjSubalgebra_eq_of_mapsTo
  intro Y hY
  obtain ⟨Z,hZ,r,he⟩ := F.exists_kernel_add_coroots ⟨Y,hY⟩
  change Y = _ at he
  rw [he,map_add,hg.1 Z hZ,map_sum]
  refine F.h.toSubmodule.add_mem Z.property (F.h.toSubmodule.sum_mem fun j _ => ?_)
  rw [map_smul,hg.2 j]
  apply F.h.toSubmodule.smul_mem
  split
  · exact F.h.toSubmodule.neg_mem (F.C j).coroot.property
  · exact (F.C j).coroot.property

theorem rootAction (hg : F.ActsByCorootReflections I g) (i : Fin n) (Y : F.h) :
    (F.α i (cartanAdjoint hg.normalizes_cartan Y)).re =
      if i ∈ I then -(F.α i Y).re else (F.α i Y).re := by
  let d := cartanAdjoint hg.normalizes_cartan
  let l := Complex.reLm.comp (F.α i)
  let c : ℝ := if i ∈ I then -1 else 1
  have hf (j : Fin n) : d (F.C j).coroot =
      if j ∈ I then -(F.C j).coroot else (F.C j).coroot := by
    apply Subtype.ext
    rw [coe_cartanAdjoint,hg.2 j]
    split <;> rfl
  have hl (j : Fin n) : l (d (F.C j).coroot) = c * l (F.C j).coroot := by
    rw [hf]
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ I <;> simp [c,hi]
    · have hz : l (F.C j).coroot = 0 := by simp [l,F.root_coroot_eq_zero hij]
      split <;> simp [hz]
  suffices l (d Y) = c * l Y by
    change l (d Y) = if i ∈ I then -l Y else l Y
    rw [this]
    by_cases hi : i ∈ I <;> simp [c,hi]
  obtain ⟨Z,hZ,r,he⟩ := F.exists_kernel_add_coroots Y
  have he' : Y = Z + ∑ j, r j • (F.C j).coroot := by
    apply (show Function.Injective F.h.incl.toLinearMap from fun _ _ e => Subtype.ext e)
    rw [map_add,map_sum]
    simp only [map_smul]
    exact he
  have hd : d Z = Z := Subtype.ext (hg.1 Z hZ)
  have hz : l Z = 0 := hZ i
  rw [he',map_add,hd,map_sum,map_add,hz,zero_add,map_add,hz,zero_add,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem of_mul_fixed {k : G} (hg : F.ActsByCorootReflections I g)
    (h : ∀ Y : F.h, R.adjoint (g * k) (Y : R.lieAlgebra) = Y) :
    F.ActsByCorootReflections I k := by
  have he (Y : F.h) : R.adjoint g (R.adjoint k (Y : R.lieAlgebra)) = (Y : R.lieAlgebra) := by
    rw [← LinearEquiv.mul_apply,← map_mul,h]
  constructor
  · intro Z hZ
    exact (R.adjoint g).injective ((he Z).trans (hg.1 Z hZ).symm)
  · intro j
    apply (R.adjoint g).injective
    rw [he]
    by_cases hj : j ∈ I <;> simp [hj,hg.2]

end RelativeCorootFamily.ActsByCorootReflections

namespace SeriesCartan
variable {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup} (T : S.SeriesCartan ρ)
  (U : Set S.splitPart) {g : G}

/-- The positive vanishing roots sent to negative roots by pullback. -/
def reversedRoots (hg : R.conjSubalgebra g T.h = T.h) :
    Finset (Fin (T.positiveVanishingRoots U).ncard) :=
  Finset.univ.filter fun i => ((T.rootNumbering U i).val
    (cartanAdjoint hg (S.splitInCartan T.hS S.regularElement))).re < 0

private theorem vanishing_regular (hu : R.HasEvenRealPairingsOn (T.testVectors U))
    (hg : R.conjSubalgebra g T.h = T.h) (hf : ∀ Z ∈ T.testVectors U, cartanAdjoint hg Z = Z)
    (i : Fin (T.positiveVanishingRoots U).ncard) :
    ((T.rootNumbering U i).val (cartanAdjoint hg (S.splitInCartan T.hS S.regularElement))).re ≠ 0 := by
  let α := (T.rootNumbering U i).val
  let β := α.comp (cartanAdjoint hg)
  have hb : R.IsCartanRoot T.h β := by
    apply (isCartanRoot_transport_iff hg β).mp
    rw [cartanRootTransport_surjective hg α]
    exact (T.rootNumbering U i).property.1
  have hz (Z) (hZ : Z ∈ T.testVectors U) : β Z = 0 := by
    rw [LinearMap.comp_apply,hf Z hZ]
    exact (T.rootNumbering U i).property.2.1 _ hZ
  obtain ⟨C⟩ := R.nonempty_realCartanRootTriple T.hh (hu _ hb hz).1
  exact S.isRoot_apply_regularElement_ne_zero (S.isRoot_splitRestriction T.hS C)

/-- In the even real system, fixing the test vectors forces the action to be
the product of precisely the reflections whose positive roots reverse sign. -/
theorem actsByCorootReflections_of_fixed (hu : R.HasEvenRealPairingsOn (T.testVectors U))
    (hI : R.IsInnerType) (hg : R.conjSubalgebra g T.h = T.h)
    (hf : ∀ Z ∈ T.testVectors U, cartanAdjoint hg Z = Z) :
    (T.vanishingFamily U hu).ActsByCorootReflections (T.reversedRoots U hg) g := by
  let F := T.vanishingFamily U hu
  let X := S.splitInCartan T.hS S.regularElement
  obtain ⟨w,hw⟩ := F.exists_actsByCorootReflections (T.reversedRoots U hg)
  have hn : R.conjSubalgebra (w : G) T.h = T.h := hw.normalizes_cartan
  have hkg : R.conjSubalgebra ((w : G) * g) T.h = T.h := by
    apply conjSubalgebra_eq_of_mapsTo
    intro Y hY
    rw [map_mul,LinearEquiv.mul_apply]
    exact adjoint_mem_of_conjSubalgebra_eq hn (adjoint_mem_of_conjSubalgebra_eq hg hY)
  have hmul (Z : T.h) : cartanAdjoint hkg Z = cartanAdjoint hn (cartanAdjoint hg Z) := by
    apply Subtype.ext
    rw [coe_cartanAdjoint,coe_cartanAdjoint,coe_cartanAdjoint,map_mul,LinearEquiv.mul_apply]
  have hfix (Z) (hZ : Z ∈ T.testVectors U) : cartanAdjoint hkg Z = Z := by
    rw [hmul,hf Z hZ]
    exact Subtype.ext (hw.1 Z (fun j => congrArg Complex.re
      ((T.rootNumbering U j).property.2.1 Z hZ)))
  have hpos (α : T.h →ₗ[ℝ] ℂ) (ha : α ∈ T.positiveVanishingRoots U) :
      0 < (α X).re * (α (cartanAdjoint hkg X)).re := by
    apply mul_pos ha.2.2
    obtain ⟨i,hi⟩ := (T.rootNumbering U).surjective ⟨α,ha⟩
    have he : α = (T.rootNumbering U i).val := congrArg Subtype.val hi.symm
    rw [he,hmul]
    have hw' : ((T.rootNumbering U i).val (cartanAdjoint hn (cartanAdjoint hg X))).re =
        if i ∈ T.reversedRoots U hg then -((T.rootNumbering U i).val (cartanAdjoint hg X)).re
        else ((T.rootNumbering U i).val (cartanAdjoint hg X)).re := hw.rootAction i _
    rw [hw']
    have hm : i ∈ T.reversedRoots U hg ↔ ((T.rootNumbering U i).val (cartanAdjoint hg X)).re < 0 := by
      simp [reversedRoots,X]
    rcases (T.vanishing_regular U hu hg hf i).lt_or_gt with hi|hi
    · rw [ite_eq_left (hm.mpr hi)]; exact neg_pos.mpr hi
    · rw [ite_eq_right (mt hm.mp hi.not_gt)]; exact hi
  have hs : R.SameVanishingChamber (T.testVectors U) X (cartanAdjoint hkg X) := by
    intro α ha hz
    rcases T.vanishingRoot_or_neg U ha hz hu with hp|hp
    · exact hpos _ hp
    · simpa using hpos _ hp
  exact hw.of_mul_fixed (adjoint_eq_of_sameVanishingChamber hI T.hh.1 hkg hfix hs)

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
