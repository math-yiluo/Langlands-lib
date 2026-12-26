import Langlands.Endoscopy.Tempered.TracePowerSlicesStatement
import Langlands.Endoscopy.Tempered.TracePowerFrameProof
import Langlands.Endoscopy.Tempered.HomogeneousRayProof
import Langlands.Endoscopy.Tempered.AdjointSlicesProof

/-! # The trace-power criterion for regular slices -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter NormedSpace

theorem tracePowerSlices : TracePowerSlicesStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ Y _ _ _ _ _ _ _ _ _ R _ _ _ _ n _ _ db _
    i ρ e t u k s I O A D N Δ c a b _ X x v χ mass hi hρ he he0 hexp ha hcyc hnd hu hgu hv
    hbr hlin hspan hD hN hA hfix hs hdim hcount hX hcov hm hr hw
  obtain ⟨C, hc, hC, hreg⟩ := tracePowerFrame i t u k hi.injective hcyc hnd hu hv
  have hcont : Continuous χ := by
    apply continuous_pi
    intro j
    exact t.toContinuousLinearMap.continuous.comp
      (continuous_const.mul (i.continuous.pow (k j + 1)))
  have hconj (g : G) (w : Y) (j : Fin n) (l : ℕ) :
      u j * i (g • w) ^ l = ρ g * (u j * i w ^ l) * ρ g⁻¹ := by
    have hp : (ρ g * i w * ρ g⁻¹) ^ l = ρ g * i w ^ l * ρ g⁻¹ :=
      Units.conj_pow (ρ.toHomUnits g) (i w) l
    rw [ha, hp, ← mul_assoc, ← mul_assoc, (hgu g j).eq, mul_assoc (ρ g)]
  have hinv (g : G) (w : Y) : χ (g • w) = χ w := by
    funext j
    unfold χ
    rw [hconj, hcyc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hscale (d : Fˣ) (w z : Y) (h : χ w = χ z) : χ (d • w) = χ (d • z) := by
    funext j
    have hj := congrFun h j
    unfold χ at hj ⊢
    simp only [Units.smul_def, map_smul, smul_pow, mul_smul_comm, hj]
  have heq (g : G) (w : Y) (z : Fin n → F) : g • C w z = C (g • w) z := by
    apply hi.injective
    rw [ha, hC, hC, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [hconj, mul_smul_comm, smul_mul_assoc]
  have hdeg (d : Fˣ) (w : Y) (z : Fin n → F) :
      C (d • w) z = C w (fun j => (d : F) ^ k j * z j) := by
    apply hi.injective
    rw [hC, hC]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Units.smul_def, map_smul, smul_pow, mul_smul_comm, smul_smul, mul_comm (z j)]
  let : Nonempty (Fin A.count) := ⟨⟨0, hcount⟩⟩
  obtain ⟨hz, B, L, ht, hB, hfull, hL, hsmall, hdet⟩ :=
    homogeneousRay X s χ b C k hs hcont hinv hscale hX hcov heq hdeg
  have hlocal (r : O) := hreg (x r) (hbr r) (hlin r) (hspan r)
  refine ⟨hcont, hinv, adjointSlices db i ρ e χ C s L A D N Δ c a B hi hρ he he0 hexp ha
    hD hN hA hfix hinv (hscale _) (fun r => hz _ (hfix r)) hB ht (Eventually.of_forall hfull)
    ?_ (fun r => ⟨(hlocal r).1, hc.continuousAt, (hlocal r).2.1⟩)
    (fun m j => hL m (X j)) hsmall (by rw [hdim]; exact hdet)
    (fun r => ⟨(hm r).1, (hm r).2 _ (hC _)⟩) (fun j => hr j _ (hC _)) hw⟩
  intro r
  obtain ⟨d, q, hd, hq, _, htop, hker⟩ := (hlocal r).2.2
  exact ⟨d, q, hd, hq, htop, hker.le⟩

end Langlands.Endoscopy.Tempered
