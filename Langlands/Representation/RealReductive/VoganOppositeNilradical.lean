import Langlands.Representation.RealReductive.VoganThetaLeviInnerType
import Langlands.Representation.RealReductive.CompactGradingNormalizer
import Langlands.Representation.RealReductive.CompactEnvelopingInduction

/-! # An invariant complement to a theta-stable parabolic -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic

open RealGrading RealReductiveGroup Langlands.Algebra
open private grading_eigenspace from Langlands.Representation.RealReductive.VoganThetaLeviInnerType
open private complexLieConj complexLieConj_involutive complexLieConj_smul
  complexLieConj_complexAdjoint from Langlands.Representation.RealReductive.CartanRootComplexConjugation
open private conj_grading_lie from Langlands.Representation.RealReductive.CompactGradingNormalizer

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- Strictly negative grading spaces for the chosen compact grading. -/
def oppositeNilradical : LieSubalgebra ℂ R.complexLieAlgebra where
  toSubmodule := positivePart (-Q.gradingElement)
  lie_mem' := fun hx hy => lie_mem_positivePart (positivePart_le _ hx) hy

theorem isCompl_oppositeNilradical :
    IsCompl Q.lie.toSubmodule Q.oppositeNilradical.toSubmodule := by
  rw [← Q.grading_nonnegative]
  constructor
  · have hd := (disjoint_positivePart_nonnegativePart_neg (-Q.gradingElement)).symm
    rw [neg_neg] at hd
    exact hd
  · apply codisjoint_iff_le_sup.mpr
    rw [← Q.grading_span]
    refine iSup_le fun c => ?_
    rcases le_or_gt 0 c with hc | hc
    · exact le_sup_of_le_left (le_iSup (fun d : {d : ℝ // 0 ≤ d} =>
        (LieAlgebra.ad ℂ _ Q.gradingElement).eigenspace (d.val : ℂ)) ⟨c, hc⟩)
    · apply le_sup_of_le_right
      change _ ≤ positivePart (-Q.gradingElement)
      intro X hx
      apply Submodule.mem_iSup_of_mem (⟨-c, neg_pos.mpr hc⟩ : {d : ℝ // 0 < d})
      rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx ⊢
      simp only [neg_lie, hx, Complex.ofReal_neg, neg_smul]

private theorem conj_positive {T S X : R.complexLieAlgebra}
    (h : ∀ Y, complexLieConj R ⁅T, Y⁆ = ⁅S, complexLieConj R Y⁆)
    (hx : X ∈ positivePart T) : complexLieConj R X ∈ positivePart S := by
  unfold positivePart at hx ⊢
  induction hx using Submodule.iSup_induction' with
  | mem c X hx =>
    apply Submodule.mem_iSup_of_mem c
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx ⊢
    rw [← h, hx, complexLieConj_smul, Complex.conj_ofReal]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem ambientNilradical_eq_positivePart : Q.ambientNilradical = positivePart Q.gradingElement := by
  simpa only [grading_eigenspace Q, ambientNilradical, nilradical, positivePart] using Q.compactGrading.choose_spec.2.2

private theorem conj_mem_iff_opposite (X : R.complexLieAlgebra) :
    complexLieConj R X ∈ Q.ambientNilradical ↔ X ∈ Q.oppositeNilradical := by
  rw [Q.ambientNilradical_eq_positivePart]
  have h : ∀ Y, complexLieConj R ⁅Q.gradingElement, Y⁆ = ⁅-Q.gradingElement, complexLieConj R Y⁆ :=
    conj_grading_lie R Q.compactGrading.choose
  constructor
  · intro hx
    have he := conj_positive h hx
    rwa [complexLieConj_involutive X] at he
  · exact conj_positive (T := -Q.gradingElement) (fun Y => by rw [neg_lie, map_neg, h,
      neg_lie, neg_neg])

theorem ad_mem_oppositeNilradical (k : Q.levi.group.maximalCompact)
    (X : Q.oppositeNilradical) :
    Q.intermediateAdjoint k X ∈ Q.oppositeNilradical := by
  rw [← Q.conj_mem_iff_opposite]
  change complexLieConj R (R.pairAdjoint (Q.levi.compactInclusion k) X) ∈ _
  rw [pairAdjoint_eq_complexAdjoint, complexLieConj_complexAdjoint, ← pairAdjoint_eq_complexAdjoint]
  obtain ⟨Y, hy, he⟩ := (Q.conj_mem_iff_opposite X).mpr X.property
  rw [← he]
  exact ⟨Q.parabolicPair.ad k Y, Q.ad_mem_nilradical k Y hy, rfl⟩

/-- The compact Levi acts on the opposite nilradical by Lie homomorphisms. -/
def oppositeAdjoint (k : Q.levi.group.maximalCompact) :
    Q.oppositeNilradical →ₗ⁅ℂ⁆ Q.oppositeNilradical where
  toLinearMap := (Q.intermediateAdjoint k ∘ₗ Q.oppositeNilradical.toSubmodule.subtype).codRestrict
    _ (Q.ad_mem_oppositeNilradical k)
  map_lie' := fun {X Y} => Subtype.ext (Q.intermediatePair.ad_lie k X Y)

theorem envelopingAdjoint_opposite (k : Q.levi.group.maximalCompact)
    (a : UniversalEnvelopingAlgebra ℂ Q.oppositeNilradical) :
    R.envelopingAdjoint (Q.levi.compactInclusion k : G)
      (LieEnvelopingEquiv.map Q.oppositeNilradical.incl a) =
    LieEnvelopingEquiv.map Q.oppositeNilradical.incl
      (LieEnvelopingEquiv.map (Q.oppositeAdjoint k) a) := by
  let j := LieEnvelopingEquiv.map Q.oppositeNilradical.incl
  have he : (R.envelopingAdjoint (Q.levi.compactInclusion k : G)).toAlgHom.comp j =
      j.comp (LieEnvelopingEquiv.map (Q.oppositeAdjoint k)) := by
    apply envelopingAlgHom_ext
    intro X
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, j, LieEnvelopingEquiv.map_generator,
      envelopingAdjoint_ι, ← pairAdjoint_eq_complexAdjoint]
    rfl
  exact DFunLike.congr_fun he a

end Langlands.RealReductive.VoganThetaParabolic
