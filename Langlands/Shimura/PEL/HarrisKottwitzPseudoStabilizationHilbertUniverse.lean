import Langlands.Shimura.PEL.HarrisKottwitzHilbertIntertwiner
import Langlands.Shimura.PEL.HarrisKottwitzHilbertSize
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationStatement
import Langlands.Shimura.PEL.HarrisKottwitzSpectralRegrouping
import Mathlib.RingTheory.Finiteness.Small

/-! # Hilbert-space universes in the Harris trace comparison -/

noncomputable section

open Algebra NumberField
open scoped BigOperators TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ

omit [IsScalarTower E F A] in
/-- Real points inject into the product of the real scalar extension of the algebra
and the real multiplier line, which are both small. -/
theorem small_realPoints : Small.{0} (D.rationalInvolution.Points ℝ) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Small.{0} (ℝ ⊗[ℚ] A) := Module.Finite.small ℝ _
  apply small_of_injective
    (f := fun g : D.rationalInvolution.Points ℝ => (g.realElement, (g.1.2 : ℝ)))
  intro g h e
  exact Subtype.ext (Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e)))

namespace RealRepresentation

variable {D C} (P : RealRepresentation.{u,v,w,h} D C)

private theorem small_space : Small.{0} P.Space := by
  let : Small.{0} (D.rationalInvolution.Points ℝ) := small_realPoints D
  exact P.irreducible.small_hilbertSpace

/-- An irreducible realization of the real group in the Hilbert-space universe `Type`. -/
def shrinkHilbert : RealRepresentation.{u,v,w,0} D C :=
  let : Small.{0} P.Space := small_space P
  P.realizeOn (equivShrink P.Space).symm

private def shrinkHilbertEquiv : P.Space ≃L[ℂ] P.shrinkHilbert.Space :=
  let : Small.{0} P.Space := small_space P
  (P.realizeOnIsometry (equivShrink P.Space).symm).toContinuousLinearEquiv

private theorem shrinkHilbertEquiv_action (g : G) (x : P.Space) :
    P.shrinkHilbertEquiv (P.action g x) = P.shrinkHilbert.action g (P.shrinkHilbertEquiv x) := by
  let : Small.{0} P.Space := small_space P
  exact P.realizeOnIsometry_action (equivShrink P.Space).symm g x

private theorem shrinkHilbert_unitary (hP : P.IsUnitaryOnNormOne) :
    P.shrinkHilbert.IsUnitaryOnNormOne := by
  let : Small.{0} P.Space := small_space P
  exact isUnitaryOnNormOne_of_isometricIntertwiner (P.realizeOnIsometry (equivShrink P.Space).symm)
    (P.realizeOnIsometry_action (equivShrink P.Space).symm) hP

end RealRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The Harris trace comparison in Hilbert universe zero implies the
comparison for Hilbert spaces in any universe. -/
theorem HarrisKottwitzPseudoStabilizationStatement.of_smallHilbert
    (hs : HarrisKottwitzPseudoStabilizationStatement.{u,v,w,a,0} D C ρ) :
    HarrisKottwitzPseudoStabilizationStatement.{u,v,w,a,h} D C ρ := by
  classical
  intro hD hr hρ χ hχ μ hμ hmeas U _ _ π hπa hπi f₁ f₂ hf₁ hf₂ hvan r P hsep hP
    hcover t₁ t₂ ht₁ ht₂
  let PS (i : Fin r) : RealRepresentation.{u,v,w,0} D C := (P i).shrinkHilbert
  let b (i : Fin r) : (P i).finitePart.toSubmodule ≃ₗ[ℂ] (PS i).finitePart.toSubmodule :=
    RealRepresentation.finitePartEquivOfIntertwiner (P i).shrinkHilbertEquiv
      (P i).shrinkHilbertEquiv_action
  have bK (i : Fin r) (k : D.archimedeanCentralizer C) (x : (P i).finitePart.toSubmodule) :
      b i ((P i).compactAction k x) = (PS i).compactAction k (b i x) :=
    RealRepresentation.finitePartEquivOfIntertwiner_compactAction _ (P i).shrinkHilbertEquiv_action k x
  have bL (i : Fin r) (X : D.complexLieAlgebra) (x : (P i).finitePart.toSubmodule) :
      b i ((P i).lie X x) = (PS i).lie X (b i x) :=
    RealRepresentation.finitePartEquivOfIntertwiner_lie _ (P i).shrinkHilbertEquiv_action X x
  have hmult (i : Fin r) : automorphicMultiplicity D C (P i) π =
      automorphicMultiplicity D C (PS i) π :=
    automorphicMultiplicity_eq_of_finitePartEquiv (b i) (bK i) (bL i)
  have hssep : Pairwise fun i j => ¬ (PS i).IsInfinitesimallyEquivalent (PS j) := by
    intro i j hij h
    obtain ⟨e, heK, heL⟩ := h
    apply hsep hij
    refine ⟨(b i).trans (e.trans (b j).symm), fun k x => (b j).injective ?_,
      fun X x => (b j).injective ?_⟩
    · simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, bK, heK]
    · simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, bL, heL]
  have hsP (i : Fin r) : (PS i).IsUnitaryOnNormOne ∧
      HasCentralCharacter σ (PS i).linearAction χ⁻¹ :=
    ⟨(P i).shrinkHilbert_unitary (hP i).1,
      (RealRepresentation.hasCentralCharacter_iff_of_intertwiner (P i).shrinkHilbertEquiv
        (P i).shrinkHilbertEquiv_action).mp (hP i).2⟩
  let raise (Q : RealRepresentation.{u,v,w,0} D C) : RealRepresentation.{u,v,w,h} D C :=
    Q.realizeOn (Equiv.ulift : ULift.{h} Q.Space ≃ Q.Space)
  let e (Q : RealRepresentation.{u,v,w,0} D C) : Q.Space ≃L[ℂ] (raise Q).Space :=
    (Q.realizeOnIsometry (Equiv.ulift : ULift.{h} Q.Space ≃ Q.Space)).toContinuousLinearEquiv
  have he (Q : RealRepresentation.{u,v,w,0} D C) (g : G) (x : Q.Space) :
      e Q (Q.action g x) = (raise Q).action g (e Q x) := Q.realizeOnIsometry_action _ g x
  have hchar (Q : RealRepresentation.{u,v,w,0} D C)
      (hc : HasCentralCharacter σ Q.linearAction χ⁻¹) :
      HasCentralCharacter σ (raise Q).linearAction χ⁻¹ :=
    (RealRepresentation.hasCentralCharacter_iff_of_intertwiner (e Q) (he Q)).mp hc
  have hinf (Q : RealRepresentation.{u,v,w,0} D C) :
      HasDualInfinitesimalCharacter D C ρ Q ↔ HasDualInfinitesimalCharacter D C ρ (raise Q) :=
    RealRepresentation.hasDualInfinitesimalCharacter_iff_of_intertwiner (e Q) (he Q) ρ
  have hsvan (Q : RealRepresentation.{u,v,w,0} D C)
      (hc : HasCentralCharacter σ Q.linearAction χ⁻¹)
      (hd : ¬ HasDualInfinitesimalCharacter D C ρ Q) :
      Q.HasTrace μ f₁.toFun 0 ∧ Q.HasTrace μ f₂.toFun 0 := by
    obtain ⟨h₁, h₂⟩ := hvan (raise Q) (hchar Q hc) (fun h => hd ((hinf Q).mpr h))
    exact ⟨(RealRepresentation.hasTrace_iff_of_intertwiner (e Q) (he Q)).mpr h₁,
      (RealRepresentation.hasTrace_iff_of_intertwiner (e Q) (he Q)).mpr h₂⟩
  have hscover (Q : RealRepresentation.{u,v,w,0} D C)
      (hc : HasCentralCharacter σ Q.linearAction χ⁻¹)
      (hd : HasDualInfinitesimalCharacter D C ρ Q) (hm : automorphicMultiplicity D C Q π ≠ 0) :
      ∃ j, Q.IsInfinitesimallyEquivalent (PS j) := by
    let d := RealRepresentation.finitePartEquivOfIntertwiner (e Q) (he Q)
    have dK := RealRepresentation.finitePartEquivOfIntertwiner_compactAction (e Q) (he Q)
    have dL := RealRepresentation.finitePartEquivOfIntertwiner_lie (e Q) (he Q)
    have hdMult : automorphicMultiplicity D C Q π = automorphicMultiplicity D C (raise Q) π :=
      automorphicMultiplicity_eq_of_finitePartEquiv d dK dL
    obtain ⟨j, c, hcK, hcL⟩ := hcover (raise Q) (hchar Q hc) ((hinf Q).mp hd) (hdMult ▸ hm)
    refine ⟨j, d.trans (c.trans (b j)), ?_, ?_⟩
    · intro k x
      simp only [LinearEquiv.trans_apply, d, dK, hcK, bK]
    · intro X x
      simp only [LinearEquiv.trans_apply, d, dL, hcL, bL]
  have hs₁ (i : Fin r) : (PS i).HasTrace μ f₁.toFun (t₁ i) :=
    (RealRepresentation.hasTrace_iff_of_intertwiner (P i).shrinkHilbertEquiv
      (P i).shrinkHilbertEquiv_action).mp (ht₁ i)
  have hs₂ (i : Fin r) : (PS i).HasTrace μ f₂.toFun (t₂ i) :=
    (RealRepresentation.hasTrace_iff_of_intertwiner (P i).shrinkHilbertEquiv
      (P i).shrinkHilbertEquiv_action).mp (ht₂ i)
  simp only [hmult]
  exact hs hD hr hρ χ hχ μ hμ hmeas π hπa hπi f₁ f₂ hf₁ hf₂ hsvan r PS hssep hsP hscover t₁ t₂ hs₁ hs₂

end Langlands.Shimura.KottwitzReal
