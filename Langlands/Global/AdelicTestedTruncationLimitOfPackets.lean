import Langlands.Global.AdelicDenseTestedTruncationLimit
import Langlands.Global.AdelicCharacteristicSpectralTestLimit
import Langlands.Global.AdelicCharacteristicSectorExhaustion
import Langlands.Global.AdelicCharacteristicPairingContinuity

/-! # Tested truncation limits from vanishing wave-packet pairings

This file derives the tested-limit hypothesis of `TruncationAnalyticAssemblyStatement` (module
`Langlands.Global.AdelicTruncationAnalyticAssembly`) from the two analytic inputs of Lemmas 7.5
and 7.6 of P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023), 109107
(journal pp. 31–32): the vanishing of the pairing of wave packets with the test form on a dense
open set of parameters (the conclusion of Lemma 7.4 there), and the tested decay of the
regularized pairing on the same set (Lemma 7.6). The tested limit on the dense set
(Lemma 7.7 in tested form) is extended to the whole open region with
`denseTestedTruncationLimit`, using the comparable increments of Lemma 7.2.
`TestedTruncationLimitOfWavePacketsStatement` is proved by `testedTruncationLimitOfWavePackets`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ImaginaryAxis
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "QHaar" => normOneRationalQuotientHaarMeasure F G
local notation "H" => normOneSubgroup F G

/-- **Tested truncation limit from vanishing wave-packet pairings** (Delorme 2023,
Lemmas 7.5–7.7 at the unit central point, with the extension to a dense region). In positive
relative rank, with `RealCharacterDual F (fam.P fam.top)` finite-dimensional, let `E x` be a
family of functions on `G(𝔸)` jointly continuous in `(x, g)` and `Φ` a continuous function, all
left invariant under `G(F)`; let `C.compactSubgroup = K`, `C` be a rational covering, and the
characteristic regions `fam.truncationRegion hK C T₀ T` cover the norm-one quotient. Let
`U₀ ⊆ U` be open with `U₀` dense, `f T` continuous on the imaginary slice of `U` for `T` regular
above `R₀`, and the discrepancy `Δ t x = A (eT.symm t) x - f (eT.symm t) (i x)` between the
characteristic pairing `A T x = fam.truncatedPairing hK C T₀ T 1 (E x) Φ` and `f` have
exponentially small comparable increments on bounded subsets of `U` (the increment hypothesis of
`TruncationAnalyticAssemblyStatement`). Suppose that for every smooth compactly supported real
`β` with topological support in `U₀`, (a) the wave-packet pairing
`y ↦ (∫ x, β x * E x y.out) * conj (Φ y.out)` on the norm-one quotient, evaluated at the chosen
representative `y.out`, is integrable for `normOneRationalQuotientHaarMeasure F G` with integral
zero, and (b) `∫ x, β x • f (eT.symm t) (i x)` tends to zero along the sector filter. Then
`∫ x, β x • Δ t x` tends to zero along the sector filter for every such `β` with support in `U`. -/
def TestedTruncationLimitOfWavePacketsStatement : Prop :=
  (simpleRelativeRoots fam.i fam.ν).Nonempty →
  FiniteDimensional ℝ (RealCharacterDual F (fam.P fam.top)) →
  ∀ {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    (T₀ : V fam.T) {n nT : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ))
    (E : (Fin n → ℝ) → Fun) (Φ : Fun) (f : V fam.T → (Fin n → ℂ) → ℂ) (R₀ : ℝ)
    (U U₀ : Set (Fin n → ℝ)),
    let A (T : V fam.T) (x : Fin n → ℝ) := fam.truncatedPairing hK C T₀ T 1 (E x) Φ
    let Δ (t : Fin nT → ℝ) (x : Fin n → ℝ) := A (eT.symm t) x - f (eT.symm t) (imaginarySlice x)
    let l (δ : ℝ) := comap (fun t : Fin nT → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)
    C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
    (∀ q : NormOneRationalQuotient F G, ∃ T, q ∈ fam.truncationRegion hK C T₀ T) →
    (Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G => E z.1 z.2) →
    (∀ x, IsLeftInvariantUnder F G (rationalSubgroup F G) (E x)) →
    Continuous Φ → IsLeftInvariantUnder F G (rationalSubgroup F G) Φ →
    IsOpen U → IsOpen U₀ → U₀ ⊆ U → Dense U₀ →
    (∀ T, fam.IsRegularTruncationParameter R₀ T →
      ContinuousOn (fun x => f T (imaginarySlice x)) U) →
    (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
      ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ x ∈ B₀,
        ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
          fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
          dist (Δ t x) (Δ (t + s) x) ≤ B * Real.exp (-ε * ‖t‖)) →
    (∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ U₀ →
      Integrable (fun y : NormOneRationalQuotient F G =>
        (∫ x, (β x : ℂ) * E x (y.out : H).val) * starRingEnd ℂ (Φ (y.out : H).val)) QHaar ∧
      ∫ y, (∫ x, (β x : ℂ) * E x (y.out : H).val) * starRingEnd ℂ (Φ (y.out : H).val) ∂QHaar =
        0) →
    (∀ δ : ℝ, 0 < δ → ∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      tsupport β ⊆ U₀ →
      Tendsto (fun t => ∫ x, β x • f (eT.symm t) (imaginarySlice x)) (l δ) (𝓝 0)) →
    ∀ δ : ℝ, 0 < δ → ∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      tsupport β ⊆ U → Tendsto (fun t => ∫ x, β x • Δ t x) (l δ) (𝓝 0)

set_option maxHeartbeats 1600000 in
/-- Exchange the spectral test with the characteristic integral
(`truncatedPairing_compactSpectralTest`), pass to the full quotient by dominated convergence on
the sector (`characteristicSectorIntegralLimit`), subtract the regularized decay, and extend from
the dense testing region by `denseTestedTruncationLimit`. -/
theorem testedTruncationLimitOfWavePackets : fam.TestedTruncationLimitOfWavePacketsStatement := by
  intro hroot hfin K hK C T₀ n nT eT E Φ f R₀ U U₀ A Δ l hC hCov hCover hE hEinv hΦ hΦinv
    hU hU₀ hsub hdense hf hinc hpacket hdecay δ hδ β hβ hβc hβU
  let eZ := (Module.finBasis ℝ (RealCharacterDual F (fam.P fam.top))).equivFun
  obtain ⟨R, hR₀R, hR, hRnorm⟩ := fam.exists_rootCutoff_for_one_le_norm eT hroot R₀
  have hregR {T : V fam.T} (hT : fam.IsRegularTruncationParameter R T) :
      fam.IsRegularTruncationParameter R₀ T := ⟨hT.1, fun α hα => hR₀R.trans (hT.2 α hα)⟩
  have hsector : ∀ᶠ t in l δ, t ∈ fam.truncationSector eT δ :=
    (eventually_principal.mpr (subset_rfl : fam.truncationSector eT δ ⊆ _)).filter_mono
      inf_le_right
  have htreg : ∀ᶠ t in l δ, fam.IsRegularTruncationParameter R (eT.symm t) := by
    have hr : ∀ᶠ t : Fin nT → ℝ in comap (fun t : Fin nT → ℝ => ‖t‖) atTop, R / δ ≤ ‖t‖ :=
      eventually_comap.mpr ((eventually_ge_atTop (R / δ)).mono fun r hr t ht => ht.symm ▸ hr)
    filter_upwards [hr.filter_mono (inf_le_left : l δ ≤ _), hsector] with t ht hc
    exact fam.isRegularTruncationParameter_of_mem_truncationSector eT hδ hc ht
  have hAc (T : V fam.T) : Continuous (A T) :=
    (fam.characteristicPairingContinuity hK C T₀ T 1 E Φ
      (ArthurTruncation.characteristicRegion_compact fam.connectedReductive fam.maximalSplit
        fam.coroots (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot
        fam.generic C hC hCov T₀ T) hE hΦ hEinv hΦinv).1
  have hc : ∀ᶠ t in l δ, ContinuousOn (Δ t) U := by
    filter_upwards [htreg] with t ht
    exact (hAc _).continuousOn.sub (hf _ (hregR ht))
  have htest0 : ∀ (_ : fam.positiveSplitComponent fam.top) (β' : (Fin n → ℝ) → ℝ),
      ContDiff ℝ ∞ β' → HasCompactSupport β' → tsupport β' ⊆ U₀ →
      Tendsto (fun t => ∫ x, β' x • Δ t x) (l δ) (𝓝 0) := by
    intro _ β' hβ' hβ'c hβ'U
    obtain ⟨hInt, hzero⟩ := hpacket β' hβ' hβ'c hβ'U
    have hβ'cont : Continuous fun x => (β' x : ℂ) :=
      Complex.continuous_ofReal.comp hβ'.continuous
    have hβ'cs : HasCompactSupport fun x => (β' x : ℂ) := hβ'c.comp_left Complex.ofReal_zero
    have hswap (T : V fam.T) := fam.truncatedPairing_compactSpectralTest hK C T₀
      (volume : Measure (Fin n → ℝ)) hC hCov T hE hEinv hΦ hΦinv hβ'cont hβ'cs
    have hlimA : Tendsto (fun t => ∫ x, β' x • A (eT.symm t) x) (l δ) (𝓝 0) := by
      have h := fam.characteristicSectorIntegralLimit hK C T₀ hC hCov hCover eT δ hδ _ hInt
      rw [hzero] at h
      refine h.congr fun t => ?_
      rw [← (hswap (eT.symm t)).2]
      simp only [A, Complex.real_smul]
    have hfint : ∀ᶠ t in l δ,
        Integrable (fun x => β' x • f (eT.symm t) (imaginarySlice x)) := by
      filter_upwards [htreg] with t ht
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
        · exact hβ'.continuous.continuousOn.smul (hf _ (hregR ht))
        · exact (tsupport_smul_subset_left _ _).trans (hβ'U.trans hsub)
      · exact hβ'c.smul_right
    have hsum := hlimA.sub (hdecay δ hδ β' hβ' hβ'c hβ'U)
    rw [sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hfint] with t ht
    have hAint : Integrable (fun x => β' x • A (eT.symm t) x) := by
      simpa only [A, Complex.real_smul] using (hswap (eT.symm t)).1
    rw [← integral_sub hAint ht]
    simp only [Δ, smul_sub]
  exact fam.denseTestedTruncationLimit eT eZ volume U U₀ hU hU₀ hsub hdense (fun t _ => Δ t) δ R
    hδ hR hRnorm (fun _ => hc)
    (fun S hSU hS => by
      obtain ⟨B, ε, hB, hε, hBd⟩ := hinc δ hδ S hSU hS
      refine ⟨B, ε, 0, hB, hε, fun z x hx t ht s hs hr hst => ?_⟩
      apply (hBd x hx t ht s hs (hregR hr) hst).trans
      exact le_mul_of_one_le_right (mul_nonneg hB (Real.exp_nonneg _)) (by simp))
    htest0 1 β hβ hβc hβU

end Langlands.Global.StandardParabolicFamily
