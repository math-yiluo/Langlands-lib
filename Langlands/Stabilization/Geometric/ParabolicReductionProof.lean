import Langlands.Stabilization.Geometric.ParabolicReduction
import Langlands.Stabilization.Geometric.EllipticUnipotentReductionProof

/-!
# Proof of the reduction of the parabolic terms (STF III, Proposition 2.2)

Arthur's argument: the geometric expansions write the parabolic terms as the trace formula
distributions minus their orbital parts; the coefficient identities turn the orbital parts
into the elliptic forms; Lemma 2.1 turns these into sums of translated unipotent forms; and the
spectral reduction gives the trace formula distributions as sums of discrete parts.
-/

open Langlands.Global

universe u v w r v₁ w₁ r₁ v₂ w₂ r₂

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct DistributionBasis GeometricRange

/-- Proposition 2.2(a) of STF III. -/
theorem endoscopicParabolicReduction :
    EndoscopicParabolicReductionStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C CV Q hT J u Par IT ITE Idisc IdiscE f
    hI hIE hfinI hfinE hcoef hΓ hnc hc hfinA hfinB hfinA' hfinB' hspec habs
  classical
  refine ⟨habs, ?_⟩
  have hlem := endoscopicEllipticReduction I C CV Q hT J u f hΓ hnc hc hfinA hfinB hfinA' hfinB'
  have hterm : ∀ γ, CV.endoscopicTerm orbital f γ - CV.invariantTerm orbital f γ =
      CV.ΓEell.indicator (fun e => I.aEndEllS C u e * DV.invariant e f) γ -
        DV.Γell.indicator (fun e => I.aEllS C u e * DV.invariant e f) γ := by
    intro γ
    have e1 : CV.endoscopicTerm orbital f γ = CV.aEnd γ * DV.invariant γ f := rfl
    have e2 : CV.invariantTerm orbital f γ = CV.a γ * DV.invariant γ f := rfl
    rw [e1, e2, ← sub_mul, hcoef γ, sub_mul, Set.indicator_mul_left, Set.indicator_mul_left]
  have horb : (∑ᶠ γ, CV.endoscopicTerm orbital f γ) - ∑ᶠ γ, CV.invariantTerm orbital f γ =
      I.endoscopicEllipticForm C CV u f - I.ellipticForm C u f := by
    rw [← finsum_sub_distrib hfinE hfinI, finsum_congr hterm,
      finsum_sub_distrib
        (show (Function.support (CV.ΓEell.indicator _)).Finite by rwa [Set.support_indicator])
        (show (Function.support (DV.Γell.indicator _)).Finite by rwa [Set.support_indicator])]
    simp only [Indexed.endoscopicEllipticForm, Indexed.ellipticForm, finsum_mem_def]
  rw [hspec.tsum_eq, ← hlem, ← horb, hI, hIE]
  ring

/-- Proposition 2.2(b) of STF III. -/
theorem stableParabolicReduction :
    StableParabolicReductionStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C CV Q hT J h u Par SG Sdisc f
    hf hS hb hΔ hnc hc hfin hspec habs
  classical
  refine ⟨habs, ?_⟩
  have hlem := stableEllipticReduction I C CV Q hT J h u f hf hΔ hnc hc hfin
  have hterm : ∀ δ, CV.residualTerm orbital f δ =
      CV.ΔEell.indicator (fun d => I.bEllS C h u d * DV.endoscopic d f) δ := by
    intro δ
    by_cases hδ : δ ∈ DV.Δ
    · have h0 : DV.endoscopic δ f = 0 := LinearMap.mem_ker.mp (hδ hf)
      have e1 : CV.residualTerm orbital f δ =
          CV.residualCoordinates orbital δ.1 δ.2 * DV.endoscopic δ f := rfl
      rw [e1, h0, mul_zero, Set.indicator_apply]
      split_ifs <;> simp [h0]
    · have e1 : CV.residualTerm orbital f δ = CV.b h δ * DV.endoscopic δ f := rfl
      rw [e1, hb δ hδ, Set.indicator_mul_left]
  have horb : ∑ᶠ δ, CV.residualTerm orbital f δ = I.stableEllipticForm C CV h u f := by
    rw [finsum_congr hterm]
    simp only [Indexed.stableEllipticForm, finsum_mem_def]
  rw [hspec.tsum_eq, ← hlem, ← horb, hS]
  ring

/-- Both parts of Proposition 2.2 of STF III. -/
theorem parabolicReduction : ParabolicReductionStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂} :=
  ⟨endoscopicParabolicReduction, stableParabolicReduction⟩

end Langlands.Stabilization.Geometric
