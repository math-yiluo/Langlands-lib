import Langlands.Endoscopy.CoTempered.DiagramGamma
import Langlands.Endoscopy.Parameter.TemperedProduct
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing

/-! # Conjugating the mixed quotient in the main diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Matrix Filter _root_.Topology Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.Endoscopy.LocalFactor

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : Option (QuadraticWeilLift F E)) {m n : ℕ}

private theorem norm_fixed (w : weilSubgroup F E) :
    normCharacter F E ((weilAction s).c w) = normCharacter F E w := by
  cases s with
  | none => rfl
  | some t => exact t.norm_action w

private theorem diagonal_fixed (w : weilSubgroup F E) :
    (artinNorm F E).diagonal ((weilAction s).c w) = (artinNorm F E).diagonal w := by
  cases s with
  | none => rfl
  | some t => exact t.diagonal_action w

private theorem associated_dual (A : ARep nonarchimedean (weilSubgroup F E) m)
    (h : IsConjugateSelfDual (((weilAction s).prodTrivial SL₂).prodTrivial SL₂) A.val) :
    IsConjugateSelfDual ((weilAction s).prodTrivial SL₂) (associatedArtinRep A).val := by
  obtain ⟨J, hj⟩ := h
  refine ⟨J, ?_⟩
  rintro ⟨w,d⟩
  change J.val * (A.val ((w,d),(artinNorm F E).diagonal w)).val =
    (((A.val (((weilAction s).c w,d),(artinNorm F E).diagonal ((weilAction s).c w)))⁻¹).val)ᵀ * J.val
  rw [diagonal_fixed]
  exact hj ((w,d),(artinNorm F E).diagonal w)

private theorem tensor_pairing (X : LRep nonarchimedean (weilSubgroup F E) m)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (hX : IsConjugateSelfDual ((weilAction s).prodTrivial SL₂) X.val)
    (hY : IsConjugateSelfDual ((weilAction s).prodTrivial SL₂) Y.val) :
    Nonempty (ConjugatePairing.{u,u} F E (weilAction s).c (tensorL X Y)) := by
  apply (invariantPairing_iff (weilAction s) (tensorL X Y)).mp
  apply (conjugateDualityPairing _ _ _ _).mp
  obtain ⟨J,hJ⟩ := hX
  obtain ⟨K,hK⟩ := hY
  refine ⟨tensorGL (J,K), fun t => ?_⟩
  change tensorMatrix J.val K.val * tensorMatrix (X.val t).val (Y.val t).val =
    (tensorMatrix ((X.val (((weilAction s).prodTrivial SL₂).c t))⁻¹).val
      ((Y.val (((weilAction s).prodTrivial SL₂).c t))⁻¹).val)ᵀ * tensorMatrix J.val K.val
  rw [← tensorMatrix_mul, tensorMatrix_transpose, ← tensorMatrix_mul, hJ, hK]

variable (A : ARep nonarchimedean (weilSubgroup F E) m)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

private def translatedDual : LRep nonarchimedean (weilSubgroup F E) n :=
  match s with
  | none => dualL Y
  | some t => t.conjugateL (dualL Y)

private theorem translatedDual_apply (t : LSource nonarchimedean (weilSubgroup F E)) :
    (translatedDual s Y).val t = (dualL Y).val (((weilAction s).prodTrivial SL₂).c t) := by
  cases s <;> rfl

private theorem translate_tensor (w : weilSubgroup F E) (d : SL₂) :
    (tensorL (associatedArtinRep (conjugateBlock s A)) (translatedDual s Y)).val (w,d) =
    (tensorL (associatedArtinRep A) (dualL Y)).val ((weilAction s).c w,d) := by
  change tensorGL ((conjugateBlock s A).val ((w,d),(artinNorm F E).diagonal w),
    (translatedDual s Y).val (w,d)) = tensorGL (A.val (((weilAction s).c w,d),
    (artinNorm F E).diagonal ((weilAction s).c w)),(dualL Y).val ((weilAction s).c w,d))
  rw [diagonal_fixed, translatedDual_apply]
  cases s <;> rfl

private theorem translate_gamma
    (h : IsConjugateSelfDual ((weilAction s).prodTrivial SL₂) Y.val) :
    let X := associatedArtinRep (conjugateBlock s A)
    normalizedGamma.{u,u} F E (tensorL X Y) ψ μ =
      normalizedGamma.{u,u} F E (tensorL X (translatedDual s Y)) ψ μ := by
  intro X
  obtain ⟨J,hJ⟩ := h
  apply normalizedGamma_congr F E _ _ _ _ (tensorGL (1,J))
  intro t
  apply tensorGL_intertwine
  · rw [one_mul,mul_one]
  · rw [translatedDual_apply]
    exact Units.ext (hJ t)

/-- The two quotient presentations agree, both mixed factors are nonzero
on a punctured disc, and the conjugate GL quotient extends to a sign. -/
theorem diagramGamma : DiagramGammaStatement.{u} := by
  intro p hp F E s m n A B φ ψ μ D hA hB hφ g hg num den X U V ratio
  have hY := associated_dual s B hB
  refine ⟨?_, ?_, ?_⟩
  · funext z
    dsimp only [ratio, U, V, X]
    rw [translate_gamma s A _ ψ μ hY, translate_gamma s A _ ψ μ hφ]
    symm
    apply normalizedGamma_div_conjugate F E (weilAction s).c (norm_fixed s)
      (tensorL (associatedArtinRep A) (dualL (associatedArtinRep B)))
      (tensorL (associatedArtinRep A) (dualL φ)) ψ μ _ _ (translate_tensor s A _)
      (translate_tensor s A _) (tensorGL (1, GeneralLinear.inverseTranspose n ℂ g)) _ z
    intro w
    apply tensorGL_intertwine
    · rw [one_mul,mul_one]
    · exact (map_mul (GeneralLinear.inverseTranspose n ℂ) g _).symm.trans
        ((congrArg (GeneralLinear.inverseTranspose n ℂ) (hg w)).trans (map_mul _ _ _))
  · exact (normalizedGamma_eventually_ne_zero.{u,u} _ ψ μ 0).and
      (normalizedGamma_eventually_ne_zero.{u,u} _ ψ μ 0)
  · have hX : IsConjugateSelfDual D X.val := by
      apply associated_dual
      obtain ⟨J,hJ⟩ := hA
      refine ⟨J,fun t => ?_⟩
      specialize hJ ((D.prodTrivial SL₂).c t)
      cases s <;> exact hJ
    obtain ⟨P⟩ := tensor_pairing s X _ hX hY
    obtain ⟨Q⟩ := tensor_pairing s X _ hX hφ
    apply normalizedGamma_order F E U ψ μ wdCorrectionSubquotient gammaSign _ (norm_fixed s)
      V P Q (tensorGL (1,g))
    intro w
    apply tensorGL_intertwine _ (hg w)
    rw [one_mul,mul_one]

end Langlands.Endoscopy.CoTempered.MainDiagram
