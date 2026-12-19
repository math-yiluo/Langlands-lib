import Langlands.LocalFactor.CommonClosureSpectral
import Langlands.Endoscopy.TateStrip

/-! # The constant in induction of a rank-one local factor -/

noncomputable section

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem

namespace Langlands.Endoscopy.SU21

universe u

section

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
  (e : ReciprocityFamily K) (ε : Assignment.{u,u} K)

/-- The class of the trivial line in the common closure. -/
def trivialLine (F : Extension K) : Virtual.{u,u} K F :=
  letI := (fieldData K F).topology
  characterClass K e F 1

/-- Ratio of central constants for the induced trivial representation and the
trivial representation upstairs, to be evaluated with self-dual measures. -/
def towerLambda (F E : Extension K) (h : F.field ≤ E.field)
    (ψ : AdditiveCharacter K F) (dx : HaarMeasure K F) (dz : HaarMeasure K E) : ℂ :=
  (ε F ψ dx (virtualTwist K F (1 / 2) (induce K F E h (trivialLine K e E))) : ℂ) /
    (ε E (traceCharacter K F E h ψ) dz (virtualTwist K E (1 / 2) (trivialLine K e E)) : ℂ)

/-- Monomial gamma expression. Use the inducing character for the Euler factors
and the induced Weil class for the epsilon factor. -/
def inducedGamma (F E : Extension K) (h : F.field ≤ E.field)
    (ψ : AdditiveCharacter K F) (dx : HaarMeasure K F) (χ : FieldCharacter K E) : ℂ → ℂ :=
  letI := (fieldData K E).topology
  Langlands.Endoscopy.LocalFactor.ordinaryGamma (PadicAbelian.lFactor (fieldData K E) χ)
    (PadicAbelian.lFactor (fieldData K E) χ⁻¹)
    (fun s => (ε F ψ dx (virtualTwist K F s (induce K F E h (characterClass K e E χ))) : ℂ))

end

/-- The local constant system exists, and every such system gives the rank-one
induction formula and the tower law for the central ratios. -/
def InductionStatement {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) : Prop :=
  (∃ (e : ReciprocityFamily K) (ε : Assignment.{u,u} K), IsSystem K e ε) ∧
  ∀ (e : ReciprocityFamily K) (ε : Assignment.{u,u} K), IsSystem K e ε →
    ∀ (F E : Extension K) (h : F.field ≤ E.field) (ψ : AdditiveCharacter K F)
      (dx : HaarMeasure K F) (dz : HaarMeasure K E),
      let ψE := traceCharacter K F E h ψ
      let lEF := towerLambda K e ε F E h ψ dx dz
      lEF ≠ 0 ∧
      (∀ (χ : FieldCharacter K E) (s : ℂ), inducedGamma K e ε F E h ψ dx χ s =
        lEF * TateRecovery.tateGamma (fieldData K E) χ ψE dz s) ∧
      ∀ (A : Extension K) (i : E.field ≤ A.field) (da : HaarMeasure K A),
        letI : Algebra E.field A.field := (IntermediateField.inclusion i).toAlgebra
        towerLambda K e ε F A (h.trans i) ψ dx da =
          towerLambda K e ε E A i ψE dz da * lEF ^ Module.finrank E.field A.field

end Langlands.Endoscopy.SU21
