import Langlands.Endoscopy.CoTempered.MiddleInversions
import Langlands.Endoscopy.CoTempered.MiddleTrace
import Langlands.Endoscopy.CoTempered.MixedMiddleEuler

/-! # Unit comparison for the shifted middle block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.Weil.Local GeneralLinear NormalizedIntertwining
open Langlands.LocalFactor CommonClosure MixedOperators MixedOperators.Middle
universe u t l

namespace MixedOperators.Middle
open Langlands.Endoscopy.Parameter
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {N a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (hr : 0 < r) (h₀ : r + r = b)
local notation "K" => E.asPadicField (p := p)
local notation "T" => fieldData F E
local notation "D" => BlockShape.reverse (BlockShape.ofPair a b ha hb h)

set_option maxHeartbeats 3500000 in
private theorem assemble (c : Correspondence.FullMap.{u,t,max u l} K)
    (hc : Correspondence.IsFullCorrespondence K c) (ψ : AdditiveCharacter F E)
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (P : MixedSign.Space.{u,max u l} F E a) (R : MixedSign.Space.{u,max u l} F E r)
    (ρ : NormalizedIntertwining.Blocks.{u,max u l} T D)
    (φ : MiddleEuler.Param K a) (η : MiddleEuler.Param K r) (θ : MiddleEuler.Param K b)
    (hP : Realizes.{u,t,l} c ha φ P) (hR : Realizes.{u,t,l} c hr η R)
    (hQ' : Realizes.{u,t,l} c hb θ (ρ (0 : Fin 2))) (hP' : Realizes.{u,t,l} c ha φ (ρ (1 : Fin 2)))
    (hshift : ∀ z, (MiddleEuler.poly.{u,t} (tensorL (dualL θ) φ)).eval z =
      (MiddleEuler.poly.{u,t} (tensorL (dualL η) φ)).eval (MiddleEuler.half K * z))
    (hrec : ∃ (d : ℕ) (k : ℂ), k ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      (MiddleEuler.poly.{u,t} (tensorL (dualL η) φ)).eval z =
        k * (-z)^d * (MiddleEuler.poly.{u,t} (tensorL (dualL η) φ)).eval z⁻¹) :
    IsRefinementUnit.{u,l} K ψ ν D (middleRefinement ha hb h hr h₀)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2)) ρ (middleBlocks.{u,l} ha hb h hr h₀ P R)
      (middleShifts ha hb h hr h₀) 0 := by
  let L := MiddleEuler.poly.{u,t} (tensorL (dualL η) φ)
  let M := MiddleEuler.poly.{u,t} (tensorL (dualL θ) φ)
  refine MiddleInversions.unit.{u,l} K ψ ν ha hb h hr h₀ ρ
    (middleBlocks.{u,l} ha hb h hr h₀ P R) ?_ L M ?_ ?_ hshift hrec ?_ ?_
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact hQ'.irred_adm
    · exact hP'.irred_adm
  · exact eulerPolynomial_eval_zero _
  · exact eulerPolynomial_ne_zero _
  · intro X hX
    exact Realizes.pair.{u,t,l} hc ψ ν hQ' hP' hX
  · intro i X hX
    fin_cases i <;> exact Realizes.pair.{u,t,l} hc ψ ν hR hP hX

end MixedOperators.Middle

set_option maxHeartbeats 3500000 in
/-- The normalizers after the two half-shifts and on the pinned reference pair differ
by a unit at zero, in the cleared form used in the mixed induction. -/
theorem mixedMiddleFactors : MixedMiddleFactorsStatement.{u,t,l} := by
  intro p _ F E lift _base ψ μ _hμ m d X k ε hp ht hX _pos σ hσ hc _hσ ψW _hψ ν c hfull
    hat tgt base h₁ h₂ h h₃ h₀
  let K := E.asPadicField (p := p)
  obtain ⟨φ,hφ,hP⟩ := hat.parameter
  obtain ⟨η,hη,hR⟩ := base.parameter
  obtain ⟨θ,hθ,hQ⟩ := tgt.parameter
  have hp' : Realizes.{u,t,l} c h₁ φ hat.rep := hP
  have hr' : Realizes.{u,t,l} c h₃ η base.rep := hR
  have hq' : Realizes.{u,t,l} c h₂ θ tgt.rep := hQ
  have he := MiddleTrace.comparison.{u,t} lift (Y := X k) hX (fun j => X (k.succAbove j))
    (hp k) (fun j => hp (k.succAbove j)) (fun j => ht _ (k.succAbove_ne j)) h₀ η φ θ
    (fun w v => (hη w v).trans (Fin.sum_univ_one _)) hφ
    (fun w v => (hθ w v).trans (Fin.sum_univ_one _))
  let ρ := TwistedGL.thetaBlocks K (K := F.Carrier) σ hσ hc (BlockShape.ofPair _ _ h₁ h₂ h)
    (pairBlocks.{u,l} h₁ h₂ h hat.rep tgt.rep)
  refine MixedOperators.Middle.assemble.{u,t,l} (F := F) (E := E) h₁ h₂ h h₃ h₀ c hfull ψW ν hat.rep base.rep ρ
    φ η θ hp' hr' ?_ ?_ he.1 he.2
  · exact hq'.trans (Q' := ρ (0 : Fin 2))
      (MixedOperators.twistEquiv.{u,l} σ hσ hc tgt.rep tgt.action tgt.twists).symm
  · exact hp'.trans (Q' := ρ (1 : Fin 2))
      (MixedOperators.twistEquiv.{u,l} σ hσ hc hat.rep hat.action hat.twists).symm

end Langlands.Endoscopy.CoTempered
