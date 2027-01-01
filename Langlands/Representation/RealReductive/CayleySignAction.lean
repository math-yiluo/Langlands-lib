import Langlands.Representation.RealReductive.CayleyCartanSigns
import Langlands.Representation.RealReductive.CartanLeviClassGeometry

/-! # Compact representatives of signs on the transformed Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
open RealReductiveGroup GlobalizationGroupLaw
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 2000000

namespace RealReductiveGroup
open private adjoint_mul_toUnits from Langlands.Representation.RealReductive.CartanLeviClassGeometry

/-- The compact factor has the same adjoint action on a vector if the
action on that vector commutes with the dagger involution. -/
theorem adjoint_compact_of_dagger (k : R.maximalCompact) (W : R.pSpace) {g : G}
    (hg : (k : G) * R.exp W = g) (X : R.lieAlgebra)
    (hd : R.adjoint g (R.daggerLie X) = R.daggerLie (R.adjoint g X)) :
    R.adjoint (k : G) X = R.adjoint g X := by
  let a := (R.toUnits g : A)
  let Y := R.adjoint g X
  have hu : (Y : A) * a = a * (X : A) := adjoint_mul_toUnits g X
  have ha : R.dagger a * (Y : A) = (X : A) * R.dagger a := by
    have h := adjoint_mul_toUnits g (R.daggerLie X)
    rw [hd] at h
    simpa only [coe_daggerLie, R.dagger.apply_mul, R.dagger.apply_apply] using
      congrArg (fun z : A => R.dagger z) h
  have hc : Commute (X : A) (R.dagger a * a) := by
    change (X : A) * (R.dagger a * a) = R.dagger a * a * (X : A)
    rw [← mul_assoc,← ha,mul_assoc,hu,← mul_assoc]
  have hw := (ParabolicPair.commute_logGram (g := g) hc).smul_right ((2 : ℝ)⁻¹)
  rw [← hg, logGram_mul_exp, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hw
  have he := (R.adjoint_eq_self_iff_commute (R.exp W) X).mpr (by
    rw [R.coe_toUnits_exp]
    exact hw.symm.exp_left)
  rw [← hg,map_mul,LinearEquiv.mul_apply,he]
end RealReductiveGroup

namespace ParabolicPair.RelativeCorootFamily
open RealCartanRootTriple
open private daggerLie_rootKernel from Langlands.Representation.RealReductive.RealCartanInverseCayley
open private compactDirection_ne_zero from Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot
variable {S : ParabolicPair R} (F : S.RelativeCorootFamily n) {s r : Fin n → ZMod 2} {g : G}

/-- Fix the common kernel and act on each compact direction with the indicated sign. -/
def RealizesSigns (s : Fin n → ZMod 2) (g : G) : Prop :=
  (∀ Z : F.h, (∀ j, (F.α j Z).re = 0) → R.adjoint g Z = Z) ∧
  ∀ j, R.adjoint g (F.C j).compactDirection =
    if s j = 0 then (F.C j).compactDirection else -(F.C j).compactDirection

theorem realizesSigns_single_iff (i : Fin n) (g : G) :
    F.RealizesSigns (Pi.single i 1) g ↔ F.IsSingleFlip i g := by
  constructor
  · rintro ⟨hk,hd⟩
    refine ⟨fun Z hZ => ?_, fun j => ?_⟩
    · rw [R.ad_apply,← R.coe_adjoint_apply,hk Z hZ]
    · rw [R.ad_apply,← R.coe_adjoint_apply,hd]
      by_cases h : j = i <;> simp [h]
  · rintro ⟨hk,hd⟩
    refine ⟨fun Z hZ => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
    · rw [R.coe_adjoint_apply,← R.ad_apply,hk Z hZ]
    · rw [R.coe_adjoint_apply,← R.ad_apply,hd]
      by_cases h : j = i <;> simp [h]

theorem realizesSigns_compactSigns (b : R.cartanCompactPart F.h) :
    F.RealizesSigns (F.compactSigns b).toAdd ((b : R.zeroGroup) : G) :=
  ⟨fun Z _ => b.property.1 Z Z.property,F.compactSigns_adjoint b⟩

variable {F}

theorem RealizesSigns.unique (hs : F.RealizesSigns s g) (hr : F.RealizesSigns r g) : s = r := by
  funext j
  have he := (hs.2 j).symm.trans (hr.2 j)
  have hn : (F.C j).compactDirection ≠ -(F.C j).compactDirection := by
    intro h
    apply compactDirection_ne_zero (F.C j)
    exact (smul_eq_zero.mp (show (2 : ℝ) • (F.C j).compactDirection = 0 by
      rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left (by norm_num)
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bit (s j) with h|h <;> rcases bit (r j) with k|k <;> simp_all [Ne.symm hn]

theorem RealizesSigns.exists_compact (hs : F.RealizesSigns s g) :
    ∃ k ∈ R.maximalCompact, F.RealizesSigns s k := by
  obtain ⟨⟨k,W⟩,h⟩ := (cartanHomeomorph R).surjective g
  rw [cartanHomeomorph_apply] at h
  refine ⟨k,k.property,fun Z hz => ?_,fun j => ?_⟩
  · have hd : R.adjoint g (R.daggerLie Z) = R.daggerLie Z :=
      hs.1 ⟨R.daggerLie Z, daggerLie_mem_of_isThetaStableCartan F.hh _ Z.property⟩
        (fun i => daggerLie_rootKernel (F.C i) F.hh Z (hz i))
    exact (adjoint_compact_of_dagger k W h Z (by rw [hs.1 Z hz,hd])).trans (hs.1 Z hz)
  · apply (adjoint_compact_of_dagger k W h _ ?_).trans (hs.2 j)
    rw [daggerLie_compactDirection,map_neg,hs.2]
    split <;> simp

end ParabolicPair.RelativeCorootFamily
end Langlands.RealReductive
