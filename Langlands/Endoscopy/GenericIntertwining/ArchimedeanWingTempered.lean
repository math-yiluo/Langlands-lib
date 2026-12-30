import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLProduct

/-! # Tempered induction data for the split maximal isotropic step -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura MeasureTheory SplitBC ArchimedeanGLFactor

universe w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

section Charts

variable {K : Type} [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- Split special orthogonal flag with the first maximal isotropic step. -/
abbrev specialWingPair :=
  (specialFlag m true K hp (cutLabel .sp c.finish) (cutLabel_isSelfDual c.finish)).pair

/-- The corresponding flag in the full orthogonal group. -/
abbrev fullWingPair :=
  (orthogonalFlag m true K hp (cutLabel .sp c.finish) (cutLabel_isSelfDual c.finish)).pair

theorem specialWing_compact (g : (specialWingPair c hp).leviSubgroup)
    (hg : g ∈ (specialWingPair c hp).leviGroup.maximalCompact) (i : c.finish.ends) :
    star ((specialWingEquiv c hp).symm g i).val * ((specialWingEquiv c hp).symm g i).val = 1 := by
  obtain ⟨a, rfl⟩ := (specialWingEquiv c hp).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply]
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self] at hg
  exact (leviHom_star_mul_self .sp c.finish a 1 hg).1 i

theorem fullWing_compact (g : (fullWingPair c hp).leviSubgroup)
    (hg : g ∈ (fullWingPair c hp).leviGroup.maximalCompact) (i : c.finish.ends) :
    star ((fullWingEquiv c hp).symm g i).val * ((fullWingEquiv c hp).symm g i).val = 1 := by
  obtain ⟨a, rfl⟩ := (fullWingEquiv c hp).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply]
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self] at hg
  exact (leviHom_star_mul_self .sp c.finish a 1 hg).1 i

end Charts

section Real

local notation "hp" => isPositive_ofStar_realMatrix (size SplitBC.Family.sp (m+1))
local notation "P" => specialWingPair c hp
local notation "Q" => fullWingPair c hp

theorem specialWing_exists_realProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (P).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (P).leviGroup.zeroGroup] [BorelSpace (P).leviGroup.zeroGroup]
    (μ : Measure (P).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (P).leviGroup π μ) :
    ∃ φ, IsRealProductParameter (specialWingEquiv c hp) π φ := by
  refine exists_realProductParameter (P).leviGroup hGL (specialWingEquiv c hp) ?_ π hu hi μ ht
  intro g hg i
  apply ((generalLinearStructure (c.finish.width i)).1.1 _).2
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact specialWing_compact c hp g hg i

theorem fullWing_exists_realProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (Q).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (Q).leviGroup.zeroGroup] [BorelSpace (Q).leviGroup.zeroGroup]
    (μ : Measure (Q).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (Q).leviGroup π μ) :
    ∃ φ, IsRealProductParameter (fullWingEquiv c hp) π φ := by
  refine exists_realProductParameter (Q).leviGroup hGL (fullWingEquiv c hp) ?_ π hu hi μ ht
  intro g hg i
  apply ((generalLinearStructure (c.finish.width i)).1.1 _).2
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact fullWing_compact c hp g hg i

end Real

section Complex

local notation "hp" => isPositive_ofStar_complexMatrix (size SplitBC.Family.sp (m+1))
local notation "P" => specialWingPair c hp
local notation "Q" => fullWingPair c hp

theorem specialWing_exists_complexProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (P).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (P).leviGroup.zeroGroup] [BorelSpace (P).leviGroup.zeroGroup]
    (μ : Measure (P).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (P).leviGroup π μ) :
    ∃ χ, IsComplexProductParameter (specialWingEquiv c hp) π χ := by
  refine exists_complexProductParameter (P).leviGroup hGL (specialWingEquiv c hp) ?_ π hu hi μ ht
  exact fun g hg i => ((generalLinearStructure (c.finish.width i)).2.1.1 _).2
    (specialWing_compact c hp g hg i)

theorem fullWing_exists_complexProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (Q).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (Q).leviGroup.zeroGroup] [BorelSpace (Q).leviGroup.zeroGroup]
    (μ : Measure (Q).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (Q).leviGroup π μ) :
    ∃ χ, IsComplexProductParameter (fullWingEquiv c hp) π χ := by
  refine exists_complexProductParameter (Q).leviGroup hGL (fullWingEquiv c hp) ?_ π hu hi μ ht
  exact fun g hg i => ((generalLinearStructure (c.finish.width i)).2.1.1 _).2
    (fullWing_compact c hp g hg i)

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
