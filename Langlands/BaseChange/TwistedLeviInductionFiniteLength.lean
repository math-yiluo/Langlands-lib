import Langlands.BaseChange.TwistedLeviInductionStages
import Langlands.Representation.Aubert.General.InductionFiniteLengthReflection
import Langlands.Representation.Parabolic.FiniteLengthFunctorProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist
import Langlands.Representation.Category.Contragredient
import Langlands.Representation.Twist.PullbackProof
import Langlands.LocalField.CharZeroPadicRealization

/-! # Admissibility and finite length of smooth induction inside a block Levi -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Induction FiniteLengthAssembly

universe v z

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} {B C : BlockShape n}
  {X : Type z} [AddCommGroup X] [Module ℂ X]

/-- Admissibility is preserved by relative parabolic induction. -/
theorem relInduced_isAdmissible (hCB : C.parabolic E ≤ B.parabolic E)
    (Ξ : Representation ℂ (C.Levi E) X) (hΞ : IsAdmissible Ξ) :
    IsAdmissible (smoothInduced (relParabolic E B C) (Ξ.comp (relProjection E B C))) := by
  let := compactSpace_relParabolic_quotient (E := E) B C
  refine smoothInduced_isAdmissible_of_compactSpace _ _ ?_
  exact (isAdmissible_comp_iff_of_open_surjective Ξ (relProjection E B C)
    (continuous_relProjection B C) (isOpenMap_relProjection hCB)
    (fun m => ⟨relLeviSection hCB m, relProjection_section hCB m⟩)).mpr hΞ

variable [CharZero E]

private theorem standardUnnormalizedInduced_finiteLength
    (Ξ : Representation ℂ (C.Levi E) X) (hΞ : IsSmooth Ξ)
    (hFin : IsFiniteLength ℂ[C.Levi E] Ξ.asModule) :
    IsFiniteLength ℂ[GeneralLinear n E]
      (smoothInduced (C.parabolic E) (Ξ.comp (C.leviProjection E))).asModule := by
  let T := CharZeroLocalField.topologicalData E
  let κ : C.Levi E →* ℂˣ := T.leviHalfModulus C
  have hκ : IsOpen (κ.ker : Set (C.Levi E)) := T.isOpen_ker_leviHalfModulus C
  have hs : IsSmooth (twist κ⁻¹ Ξ) := (isSmooth_twist_iff κ⁻¹ Ξ (isOpen_ker_inv hκ)).mpr hΞ
  have hf := (finiteLength_twist_iff κ⁻¹ Ξ).mpr hFin
  let A : SmoothRep.{0,v,z} ℂ (C.Levi E) := SmoothRep.of (twist κ⁻¹ Ξ) hs
  have h := (Parabolic.normalizedParabolicFiniteLength.{v,z} _ T).1 n C A hf
  change IsFiniteLength ℂ[GeneralLinear n E]
    (smoothInduced (C.parabolic E)
      (twist (κ.comp (C.leviProjection E)) ((twist κ⁻¹ Ξ).comp (C.leviProjection E)))).asModule at h
  rw [← twist_comp, twist_twist_inv] at h
  exact h

/-- Finite length is preserved by relative parabolic induction. -/
theorem relInduced_finiteLength (hCB : C.parabolic E ≤ B.parabolic E)
    (Ξ : Representation ℂ (C.Levi E) X) (hΞ : IsSmooth Ξ)
    (hFin : IsFiniteLength ℂ[C.Levi E] Ξ.asModule) :
    IsFiniteLength ℂ[B.Levi E]
      (smoothInduced (relParabolic E B C) (Ξ.comp (relProjection E B C))).asModule := by
  let I := smoothInduced (relParabolic E B C) (Ξ.comp (relProjection E B C))
  let e := ambientRelInductionStagesEquiv hCB Ξ
  have h := finiteLength_of_surjective e.toIntertwiningMap e.surjective
    (standardUnnormalizedInduced_finiteLength Ξ hΞ hFin)
  have hs : IsSmooth (I.comp (B.leviProjection E)) :=
    isSmooth_comp _ (B.leviProjectionContinuous E).continuous (smoothInduced_smooth _ _)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  let := LocalFieldTopology.generalLinear_nonarchimedean E n
  have hi := isFiniteLength_of_smoothInduced (B.parabolic E)
    (I.comp (B.leviProjection E)) hs h
  exact (finiteLength_comp_surjective_iff I (B.leviProjection E)
    (fun m => ⟨B.leviInParabolic E m, B.leviProjection_section E m⟩)).mpr hi

end Langlands.BaseChange.TwistedLeviPaleyWiener
