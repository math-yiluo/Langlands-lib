import Langlands.Endoscopy.Tempered.KostantSlicesStatement
import Langlands.Endoscopy.Tempered.KostantSplittingProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open Weighted LocalDuality StableOrbit TwistedConjugacy MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj

universe u v w i j g l o k

private theorem conventions {Q U : Type} (Δ : Outer.WhittakerFactors Q U) (t : Q) (δ : U) :
    let z := ((Δ.roots t δ * (Δ.splitting t δ * Δ.pairing t δ)⁻¹ : ℂˣ) : ℂ)
    splittingWeight Δ t δ = (if Δ.prime then z else z⁻¹) ∧
    Δ.weight t δ = (Δ.epsilon : ℂ) * splittingWeight Δ t δ := by
  cases h : Δ.prime <;>
    simp [splittingWeight, Outer.WhittakerFactors.weight, h, mul_comm, mul_left_comm, mul_assoc]

set_option maxHeartbeats 2400000 in
theorem kostantSlices : KostantSlicesStatement.{u,v,w,i,j,g,l,o,k} := by
  intro F K _ _ _ _ _ _ _ T hT G _ p hp B _ _ X _ _ _ Y S z D hY hg c hc r hr
    χ I _ E _ P v₀ a d hd M _ _ _ _ _ ν V _ _ _ _ _ ρ incl hρ hi H O A D₀ s u₀ R r₀
    hs hreg Q U Δ t δ b hb hpair hroot w Λ L
  have hw (j : Fin A.count) : w j = if Δ.prime then L j else (L j)⁻¹ := by
    have hv : L j = ((Δ.roots (t j) (δ j) *
        (Δ.splitting (t j) (δ j) * Δ.pairing (t j) (δ j))⁻¹ : ℂˣ) : ℂ) := by
      dsimp only [L]
      rw [← hb j, (S.orbit χ _).factor_smul (b j), S.value, hpair j]
    rw [hv]
    exact (conventions Δ (t j) (δ j)).1
  obtain ⟨g, hgY⟩ := hreg
  have hbase : incl (A.term (R r₀)).x = ρ g⁻¹ • Y.val := by
    rw [← hgY, ← hi, inv_smul_smul]
  have hone : L (R r₀) = 1 := by
    dsimp only [L]
    rw [hbase]
    exact ((kostantSplitting F K T hT G p hp B X Y S z D hY hg c hc r hr).2
      χ (ρ g⁻¹) (hρ g⁻¹)).2 P v₀ a d hd _ (hroot _)
  have hΛ : w (R r₀) = 1 := by rw [hw, hone, inv_one, ite_self]
  have he (j : Fin A.count) : Δ.weight (t j) (δ j) = (Δ.epsilon : ℂ) * w j :=
    (conventions Δ (t j) (δ j)).2
  refine ⟨hw, hs w, hΛ, ?_, by rw [he, hΛ, mul_one]⟩
  simp_rw [he]
  exact hs (fun j => (Δ.epsilon : ℂ) * w j)

end Langlands.Endoscopy.Tempered
