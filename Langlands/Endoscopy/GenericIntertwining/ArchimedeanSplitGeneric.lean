import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRoots
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # The generic Jacquet cell of a minimal split chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory Langlands.LinearLieGroup
open scoped Matrix

open private root_map from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOpposition
open private subgroupEquiv continuousConjugation from
  Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

private theorem exp_surj (P : ParabolicPair R) {g : G} (hg : g ∈ P.nilradicalSubgroup) :
    ∃ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical ∧ R.exp X = g := by
  obtain ⟨Y, hY⟩ := P.nilradicalExpHomeomorph.surjective ⟨g, hg⟩
  have hl : P.nilradical ≤ R.lieAlgebra.toSubmodule := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  exact ⟨⟨Y, hl Y.property⟩, Y.property, congrArg Subtype.val hY⟩

include p in
theorem maps_nilradical (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    P.nilradical.map (R.ad w.rep⁻¹) = P.oppositePair.nilradical := by
  have he := p.unique hP (p.opposite hw p.root_positive)
  have h : w.split.symm.dualMap p.root = -p.root := neg_eq_iff_eq_neg.mp he.symm
  rw [← p.rootSpace_eq hP, root_map, h, p.opposite_rootSpace_eq hP]

include p in
theorem conjugate_mem (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (g : G) :
    w.rep * g * w.rep⁻¹ ∈ P.nilradicalSubgroup ↔ g ∈ P.oppositePair.nilradicalSubgroup := by
  have hm := p.maps_nilradical hP hw
  constructor
  · intro hn
    obtain ⟨X, hX, he⟩ := exp_surj P hn
    have hy : (R.adjoint w.rep⁻¹ X : 𝔸) ∈ P.oppositePair.nilradical := by
      rw [← hm, R.coe_adjoint_apply, ← R.ad_apply]
      exact ⟨_, hX, rfl⟩
    have h := P.oppositePair.exp_mem_nilradicalSubgroup hy
    rwa [R.exp_adjoint_eq, he, inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right] at h
  · intro hn
    obtain ⟨X, hX, rfl⟩ := exp_surj P.oppositePair hn
    rw [← R.exp_adjoint_eq]
    apply P.exp_mem_nilradicalSubgroup
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    rw [← hm] at hX
    obtain ⟨Y, hY, he⟩ := hX
    rwa [← he, ← R.ad_mul, mul_inv_cancel, R.ad_one]

/-- Conjugation from the opposite nilradical to the upper root group. -/
def oppositeEquiv (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    P.oppositePair.nilradicalSubgroup ≃ₜ* P.nilradicalSubgroup :=
  subgroupEquiv (continuousConjugation w.rep) _ _ (p.conjugate_mem hP hw)

include p in
theorem compact_weyl : ι sl2Weyl ∈ R.maximalCompact := by
  apply p.compact
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)

theorem genericCell (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    GenericCell P.oppositePair P (p.cell μ) (p.character ψ) where
  minimal := hP
  standard := ⟨⟨le_rfl, fun _ h => h.2.le⟩⟩
  opposite := by
    rw [P.coverNbar_id_eq]
    ext g
    change ι sl2Weyl * g * (ι sl2Weyl)⁻¹ ∈ P.nilradicalSubgroup ↔ _
    rw [hw, p.conjugate_mem hP hw]
  compact := p.compact_weyl
  radical g := by
    change ι sl2Weyl * g * (ι sl2Weyl)⁻¹ ∈ P.nilradicalSubgroup ↔ _
    rw [hw, p.conjugate_mem hP hw]
  continuous := p.continuous_character ψ
  unitary := p.norm_character ψ
  generic α hα := by
    have ha := hα.1
    rw [P.positiveRoots_oppositePair] at ha
    obtain ⟨β, hβ, rfl⟩ := ha
    obtain ⟨n, hn⟩ := p.nontrivial_character ψ
    obtain ⟨m, hm⟩ := (p.oppositeEquiv hP hw).surjective n
    obtain ⟨X, hX, he⟩ := exp_surj P.oppositePair m.property
    refine ⟨X, ?_, n, ?_, hn⟩
    · change (X : 𝔸) ∈ P.rootSpace (-β)
      rwa [← p.unique hP hβ, p.opposite_rootSpace_eq hP]
    · change (n : G) = ι sl2Weyl * R.exp X * (ι sl2Weyl)⁻¹
      rw [hw, he]
      exact congrArg Subtype.val hm.symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
