import Langlands.Endoscopy.TwistedTransferFactor.GeometricDatum
import Langlands.Endoscopy.TwistedTransferFactor.LambdaProof

/-! # Identifying both characters on the auxiliary diagram

Both character comparisons and uniqueness for the central twist use the same
torus correspondence supplied by the geometric datum.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer CentralPairing

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem geometricDatum : GeometricDatumStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ α θ φ N E M
  have hω := omegaCharacter F (AlgebraicClosure F) (WeilSide F) (weilProjection F)
    M.art M.pairing M.correspondence G M.reductive M.L M.centre M.a M.datum
  have hp (n : Convention) : Omega M.pairing n M.centre M.a (M.omega n) :=
    Classical.epsilon_spec (hω.2.2.1 n).exists
  have hu (n : Convention) (χ : rationalPoints G →* ℂˣ) :
      Omega M.pairing n M.centre M.a χ ↔ χ = M.omega n :=
    ⟨fun h => (hω.2.2.1 n).unique h (hp n), fun h => h.symm ▸ hp n⟩
  have hi : M.omega .renormalized = (M.omega .prime)⁻¹ := by
    symm
    rw [← hu, hω.2.2.2.2.1, inv_inv (M.omega .prime)]
    exact hp _
  let z := auxiliaryZExtension E M.simplyConnected
  have hAux := lambdaCharacter F (AlgebraicClosure F) (WeilSide F) (weilProjection F)
    M.art M.pairing M.correspondence M.datum H z M.target M.dual M.closed M.action M.zPair
  refine ⟨?_, hi, hAux.2.1, ?_, ?_⟩
  · intro n ω χ
    rw [← hω.2.2.2.1, hu]
    exact and_congr_right fun _ => hAux.1 n χ
  · intro c x
    have hl : M.lambda .renormalized = (M.lambda .prime)⁻¹ := hAux.2.1
    simp only [GeometricDatum.multiplier, hi, hl, MonoidHom.inv_apply, mul_inv, inv_inv]
  · intro g
    obtain ⟨ν, ⟨hν, hψ, _⟩, _⟩ := hAux.2.2 g
    have ht := (zTwist M.datum F (AlgebraicClosure F) H z M.target M.dual M.closed
      (weilProjection F) M.action M.zPair).1 g
    refine ⟨ν, ⟨hν, ?_⟩, fun ν₂ hν₂ => ht.unique hν₂.1 hν⟩
    intro n
    obtain ⟨ψ, ⟨hψ, hg⟩, _⟩ := hψ n
    refine ⟨ψ, ⟨hψ, ?_⟩, fun ψ' hψ' =>
      (corresponds_unique M.correspondence n hψ.1).unique hψ'.1 hψ⟩
    intro c x
    change (g.lambdaH M.pairing n c)⁻¹ * M.omega n x =
      (ψ (E.includeCenter c))⁻¹ * ((M.zPair.lambdaH M.pairing n c)⁻¹ * M.omega n x)
    rw [hg, MonoidHom.mul_apply, MonoidHom.comp_apply, mul_inv, mul_assoc]
    rfl

end Langlands.Endoscopy.TwistedTransferFactor
