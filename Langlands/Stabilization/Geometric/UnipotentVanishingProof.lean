import Langlands.Stabilization.Geometric.UnipotentVanishing
import Langlands.Stabilization.Geometric.ParabolicReductionProof

/-!
# Proof of the vanishing of the sums of translated unipotent terms (STF III, (9.3), (9.4))

The parabolic terms vanish term by term. The discrete terms vanish after regrouping. The
identities (9.3) and (9.4) then follow from Proposition 2.2.
-/

open Langlands.Global

universe u v w r v₁ w₁ r₁ v₂ w₂ r₂ n

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct DistributionBasis GeometricRange

/-- `I^E_par(f) = I_par(f)` (STF III, p. 128). -/
theorem endoscopicParabolicVanishing : EndoscopicParabolicVanishingStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ V TV Par f hcoef hsupp hloc
  classical
  unfold ParabolicTerms.endoscopicPar ParabolicTerms.invariantPar
  refine Finset.sum_congr rfl fun M _ => ?_
  congr 1
  refine finsum_congr fun γ => ?_
  unfold ParabolicTerms.endoscopicTerm ParabolicTerms.invariantTerm
  rw [hcoef M γ]
  by_cases hγ : γ ∈ (Par.term M).basis.Γorb
  · rw [hloc M γ hγ]
  · rw [hsupp M γ hγ, zero_mul, zero_mul]

/-- `S^G_par(f) = 0` for unstable `f` (STF III, p. 128). -/
theorem stableParabolicVanishing : StableParabolicVanishingStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ V TV DV Par Pr f hf hne hpr
  classical
  unfold ParabolicTerms.stablePar
  refine Finset.sum_eq_zero fun M _ => ?_
  have hM : ∀ e, ∑ᶠ δ, Par.stableTerm M e f δ = 0 := by
    intro e
    refine finsum_eq_zero_of_forall_eq_zero fun δ => ?_
    unfold ParabolicTerms.stableTerm
    by_cases he : Pr M e
    · rw [hpr M e he δ f hf, mul_zero]
    · rw [hne M e he δ, LinearMap.zero_apply, mul_zero]
  simp only [hM, mul_zero, Finset.sum_const_zero]

/-- The identity (9.3) of STF III. -/
theorem endoscopicUnipotentVanishing :
    EndoscopicUnipotentVanishingStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂,n} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C CV Q hT J u Par IT ITE Idisc IdiscE N imNorm Inu InuE f
    hI hIE hfinI hfinE hcoef hΓ hnc hc hfinA hfinB hfinA' hfinB' hspec habs hcoefM hsuppM hloc
    hgr hgrE h91
  have h22 := (endoscopicParabolicReduction I C CV Q hT J u Par IT ITE Idisc IdiscE f hI hIE
    hfinI hfinE hcoef hΓ hnc hc hfinA hfinB hfinA' hfinB' hspec habs).2
  have hpar := endoscopicParabolicVanishing Par f hcoefM hsuppM hloc
  have hdisc : ∀ t, IdiscE t f - Idisc t f = 0 := by
    intro t
    rw [hgr t, hgrE t, sub_eq_zero]
    exact finsum_mem_congr rfl fun ν _ => h91 ν
  have htsum : (∑' t, (IdiscE t f - Idisc t f)) = 0 := by simp only [hdisc, tsum_zero]
  rw [htsum, hpar, sub_self] at h22
  linear_combination h22

/-- The identity (9.4) of STF III. -/
theorem stableUnipotentVanishing :
    StableUnipotentVanishingStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂,n} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C CV Q hT J h u Par Pr SG Sdisc N imNorm Snu f
    hf hS hb hΔ hnc hc hfin hspec habs hne hpr hgr h92
  have h22 := (stableParabolicReduction I C CV Q hT J h u Par SG Sdisc f hf hS hb hΔ hnc hc hfin
    hspec habs).2
  have hpar := stableParabolicVanishing DV Par Pr f hf hne hpr
  have hdisc : ∀ t, Sdisc t f = 0 := by
    intro t
    rw [hgr t]
    simp only [h92, finsum_zero]
  have htsum : (∑' t, Sdisc t f) = 0 := by simp only [hdisc, tsum_zero]
  rw [htsum, hpar] at h22
  linear_combination h22

/-- The parabolic vanishings of p. 128 and the identities (9.3) and (9.4) of STF III. -/
theorem unipotentVanishing : UnipotentVanishingStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂,n} :=
  ⟨endoscopicParabolicVanishing, stableParabolicVanishing, endoscopicUnipotentVanishing,
    stableUnipotentVanishing⟩

end Langlands.Stabilization.Geometric
