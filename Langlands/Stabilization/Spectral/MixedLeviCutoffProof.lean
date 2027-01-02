import Langlands.Stabilization.Spectral.MixedLeviCutoff
import Langlands.Global.AdelicLeviSquareIntegrableChartBound
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # The mixed cutoff integral from the two chart bounds -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces

namespace Langlands.Stabilization.Spectral

/-- Strictly negative relative rates for the first factor suffice against
zero rates for the second factor. -/
theorem mixedLeviCutoff : MixedLeviCutoffStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν D hρ K hKmax hK hKall hKpos N d rho hsmooth hcalc hrho
  classical
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  obtain ⟨c, hc⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay
    relativeTruncationRapidDecay hG hi hν D hρ hKmax hK hKall hKpos rho hsmooth hrho
  refine ⟨c, fun SQ SR hSQ hproper hle φ ψ hφ hψ Tp hTp => ?_⟩
  have hRQ : SR ⊆ SQ := hproper.1
  have hne : SR ≠ SQ := fun h => hproper.2 (h ▸ Finset.Subset.refl _)
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hSRΔ : (SR : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun β hβ => (mem_simpleFinset hG hi).mp (hSR hβ)
  have hφA : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho
      (fam.finsetIndex SQ) φ := hφ.1
  have hφc : Continuous φ := hφA.2.1.1
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφA.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφA.1).1
  have hf₁m : Measurable (relativeTruncation hG hi D hK hρ SR Tp φ) :=
    measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφc.measurable hφU
  have hf₁P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set (characterLattice T))), ∀ x,
      relativeTruncation hG hi D hK hρ SR Tp φ (r * x) =
        relativeTruncation hG hi D hK hρ SR Tp φ x := by
    intro r hr x
    let a : rationalSubgroup F G := ⟨r, rationalImage_le_rationalSubgroup _ hr⟩
    have ha : a ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set (characterLattice T))) :=
      (mem_parabolicRationalSubgroup_iff a).mpr hr
    have hφP' : ∀ b ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set (characterLattice T))),
        ∀ x, φ ((b : AdelicGroupPoints F G) * x) = φ x :=
      fun b hb x => hφP b ((mem_parabolicRationalSubgroup_iff b).mp hb) x
    exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSRΔ hφP' ⟨a, ha⟩ x
  have hφR := constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth
    hrho _ _ hle φ hφA
  have hΛφ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hφc hφA.1
  have hdecφ := hc SR hSR _ hφR Tp hTp
  rw [hΛφ] at hdecφ
  have hfuφ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφA.1
  obtain ⟨m₁, n₁, pts₁, ℓ₁, Dv₁, Gc₁, hint₁, hDv₁, -, hΘ₁⟩ :=
    exists_interpolation_relativeTruncation_of_squareIntegrable hG hi hν D hK hρ rho hsmooth hrho
      hKmax hSQ hRQ hne hle Tp hφ
  have hψm := hψ.1.2.1.1.measurable
  have hψP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hψ.1.1).1
  have h₁ := hasRapidChartBound_of_interpolation hG hi hν hK hρ hSQ hRQ hle hfuφ hdecφ
    pts₁ ℓ₁ hint₁ {1} isCompact_singleton
  have h₂ := hasModerateChartBound_of_squareIntegrable hG hi hν hK hle rho hsmooth hcalc
    hKmax hψ {1} isCompact_singleton
  obtain ⟨ε, hε, hfin⟩ := exists_lintegral_leviPairingKernelOf_le hG hi hν D hK hρ hSQ hRQ hle
    Tp hf₁m hψm hf₁P hψP (fun a => ∑ j, ‖ℓ₁ j a‖)
    (fun a => ‖fam.halfModulus (fam.finsetIndex SR) a.val‖)
    (fun a => Finset.sum_nonneg fun j _ => norm_nonneg _) (fun a => norm_nonneg _)
    (n₂ := 0) Dv₁ (fun _ => 0) Gc₁ (fun _ => 1) (fun β => by simpa using hDv₁ β) hΘ₁
    (fun _ _ _ _ _ _ _ => by
      simp only [pow_zero, zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one]
      exact le_rfl)
    {1} h₁ h₂
  obtain ⟨C, hC, hbound⟩ := hfin 0 (fun _ => by simpa using hε.le)
  exact (hbound 1 (Set.mem_singleton _)).trans_lt hC

end Langlands.Stabilization.Spectral
