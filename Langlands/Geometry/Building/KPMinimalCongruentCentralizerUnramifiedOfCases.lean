import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedCases

/-! # The centralizer Moy–Prasad isomorphism over `F^ur` from its two cases

The three alternatives of KP §13.5 are covered by the two case statements of
`KPMinimalCongruentCentralizerUnramifiedCases`: alternative (2) by the integer-shift case and
alternatives (1) and (3) by the double-depth case. Together they give
`MinimalCongruentCentralizerUnramifiedIsomorphismStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- `MinimalCongruentCentralizerUnramifiedIsomorphismAt` for `P`, `hZ`, `r` and `s` is the
conclusion of `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` for these data. -/
theorem minimalCongruentCentralizerUnramifiedIsomorphism_of_forall
    (h : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u})
      (r s : ℝ≥0), 0 < r → r ≤ s → MoyPrasadAlternative F G r s →
        MinimalCongruentCentralizerUnramifiedIsomorphismAt P hZ r s) :
    MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u} := by
  intro F _ _ _ _ G _ P hZ r s hr hrs halt ZK zK conjLie
  have hAt := h F G P hZ r s hr hrs halt
  unfold MinimalCongruentCentralizerUnramifiedIsomorphismAt at hAt
  have eZ : ZK = P.unramifiedCentralizerMoyPrasad := rfl
  have ez : zK = P.unramifiedCentralizerLie hZ := rfl
  have ec : conjLie = fun σ X => (GenericLie.equiv (fixedFieldIntegers F)
      (baseChanged F (inertiaFixedField F) P.centralizer.Z)).symm
        (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) P.centralizer.Z σ
          (GenericLie.equiv (fixedFieldIntegers F)
            (baseChanged F (inertiaFixedField F) P.centralizer.Z) X)) := rfl
  -- Restate the goal using the three local definitions before clearing their values.
  show ∃ φ : ZK r →* Multiplicative (zK r ⧸ (zK s).addSubgroupOf (zK r)),
      Function.Surjective φ ∧ φ.ker = (ZK s).subgroupOf (ZK r) ∧
      ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (g : ZK r) (X : zK r),
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈ ZK r)
          (hX : conjLie σ X ∈ zK r),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)
  clear_value ZK zK conjLie
  subst eZ ez ec
  with_reducible exact hAt

/-- **KP Theorem 13.5.1 (1) over `F^ur` for the centralizer, from its two cases.** The
integer-shift case (alternative (2)) and the double-depth case (alternatives (1) and (3)) give
`MinimalCongruentCentralizerUnramifiedIsomorphismStatement`. -/
theorem minimalCongruentCentralizerUnramifiedIsomorphism_of_cases
    (h₂ : MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement.{u})
    (h₁₃ : MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement.{u}) :
    MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u} := by
  apply minimalCongruentCentralizerUnramifiedIsomorphism_of_forall
  intro F _ _ _ _ G _ P hZ r s hr hrs halt
  rcases halt with h1 | h2 | h3
  · exact h₁₃ F G P hZ r s hr hrs (Or.inl h1)
  · exact h₂ F G P hZ r s hr hrs h2
  · exact h₁₃ F G P hZ r s hr hrs (Or.inr h3)

end Langlands.Geometry.Building
