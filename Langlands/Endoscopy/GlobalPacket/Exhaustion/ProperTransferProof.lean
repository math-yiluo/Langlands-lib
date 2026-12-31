import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperTransfer
import Langlands.Stabilization.StandardModel.LevelComparisonProof
import Langlands.Stabilization.StandardModel.LevelSumsProof
import Langlands.Stabilization.StandardModel.WeylRegroupingProof
import Langlands.Stabilization.StandardModel.EndoscopicRegroupingProof
import Langlands.Stabilization.StandardModel.FibreComparisonProof

/-! # Regrouping the proper terms with an unchanged stable self-datum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.StandardModel

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r g d w m n u₁ u₂ u₃ o

theorem properTransfer : ProperTransferStatement.{v,p,r,g,d,w,m,n,u₁,u₂,u₃,o} := by
  intro F _ _ X _ _ M D Q q t c A _ _ _ _ _ κ H _ _ J B Y σ S h hlift
  obtain ⟨hempty, W, wg, P, pg, L, ψ, p₀, R, hs, ha, hσ, T, O, og, H₀, e₀,
    hd, hb, he, hi, lifts⟩ := hlift
  refine ⟨hempty, fibreComparison.{m,n}.1, W, wg, P, pg, L, ψ, p₀, R, hs, ha, hσ, T,
    (classicalConstant H₀ ψ.Components : ℝ), hd, hb, ?_⟩
  intro l hl
  let f : X.D.symmetric σ := ⟨l.val, hl⟩
  obtain ⟨⟨reg⟩, y, hm, ⟨ell⟩⟩ := lifts l hl
  let value : J → ℂ := fun e => (B.Y e).component (q ∘ (B.M e).T.transfer.val) (Y e) c (y e)
  have hkeep : LevelSums.replace value e₀ (value e₀) = value := by
    funext e
    by_cases h : e = e₀ <;> simp [LevelSums.replace, h]
  let δ := D.level S h
  have ordinary : LevelComparison.Ordinary.{u₁,u₂,u₃,0,0,0,m,n,o} :=
    (levelComparison.{u₁,u₂,u₃,0,0,0,m,n,0,o} levelSums weylRegrouping endoscopicRegrouping).1
  have hsum := ordinary H δ (δ.fibre (q ∘ classOf) t c) l R T f hs ha hσ H₀
    (B.active S) B.iota value e₀ (value e₀) (value e₀) he hi rfl reg (by rw [hkeep]; exact ell)
  refine ⟨y, hm, f, rfl, hsum.1, ?_⟩
  exact (sub_add_cancel _ (value e₀)).symm.trans hsum.2

end Langlands.Endoscopy.GlobalPacket.Exhaustion
