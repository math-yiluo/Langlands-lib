import Langlands.Endoscopy.LieTrace.ConicFourier
import Langlands.Endoscopy.LieTrace.ConicDensities

/-! # The conic local criterion by finite-dimensional dilation and descent -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Filter LieAlgebra MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  Hecke.TestFunction Tempered
open scoped _root_.Topology NNReal

namespace ConicGerm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (ψ : UnitaryAdditiveCharacter F)
  {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
  [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
  (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)

omit [CharZero F] in
private theorem restrict_match {p : Fˣ} (hp : Tendsto (fun n : ℕ => (p : F) ^ n) atTop (𝓝 0))
    (D : Distribution Y) (h : LocalHoweBounds (tripleCone Y)
      (fun n => (dilates p D n).comp (pairingFourierSB ψ hs hn dY))) :
    let V := (tailKernel (dilates p D)).dualAnnihilator
    FiniteDimensional ℂ V ∧ ∃ d ∈ V, (DensityAt dY.measure d 0 → DensityAt dY.measure D 0) := by
  obtain ⟨L, _, hc, W, hW, hw⟩ := h.2
  obtain ⟨U, ho, hu, hU⟩ := localRange ψ hs hn dY L hc
  let J := (pairingFourierSB ψ hs hn dY).comp (latticeInvariantTests L).subtype
  let B := (scalarDilation p (A := Y)).toLinearMap
  have hj (f : SchwartzBruhat Y) : ∀ᶠ n : ℕ in atTop, (B ^ n) f ∈ LinearMap.range J := by
    filter_upwards [shrink p hp (ho.mem_nhds hu) (isCompact_support f)] with n hsh
    unfold B
    rw [pow_dilate]
    exact hU _ (hsh f Set.Subset.rfl)
  have hw' : ∀ᶠ n in atTop, (dilates p D n).comp J ∈ W := hw
  obtain ⟨n, d, hd, he⟩ :=
    match_tail (U := ↥(latticeInvariantTests L)) (dilates p D) J W hw'
  refine ⟨finite_tail (U := ↥(latticeInvariantTests L)) (dilates p D) J W hw' B
    (dilates_shift p D) hj, d, hd, ?_⟩
  intro hden
  refine transfer dY (p ^ n) D d hden U ho hu ?_
  intro f hf
  obtain ⟨u, rfl⟩ := hU f hf
  exact he u

omit [CharZero F] [IsTopologicalAddGroup Y] in
private theorem dual_step (t : Fˣ) (c : ℂ) (hc : ‖dilationRadius t‖ ^ Module.finrank F Y < ‖c‖)
    (d : Distribution Y) (hd : d.comp (scalarDilation (t ^ 2)).toLinearMap = c • d) :
    let Q := d.comp (pairingFourierSB ψ hs hn dY)
    ∃ b : ℂ, ‖b‖ ≤ ‖dilationRadius t‖ ^ Module.finrank F Y ∧
      Q.comp (scalarDilation (t ^ 2)).toLinearMap - b • Q = 0 := by
  let r := ‖dilationRadius t‖ ^ Module.finrank F Y
  have hr : 0 ≤ r := by unfold r; positivity
  have hc' : 0 < ‖c‖ := hr.trans_lt hc
  have hcz := norm_pos_iff.mp hc'
  let a := (dilationRadius t ^ 2) ^ Module.finrank F Y
  refine ⟨a / c, ?_, ?_⟩
  · have ha : ‖a‖ = r * r := by
      unfold a
      rw [norm_pow, norm_pow, sq, mul_pow]
    rw [norm_div, ha, div_le_iff₀ hc']
    exact mul_le_mul_of_nonneg_left hc.le hr
  · have hj : (((distribHaarChar F (t ^ 2) ^ Module.finrank F Y : ℝ≥0) : ℝ) : ℂ) = a := by
      simp only [a, dilationRadius, map_pow, NNReal.coe_pow, Complex.ofReal_pow]
    have hinv (f : SchwartzBruhat Y) : d f = c * d (scalarDilation (t ^ 2)⁻¹ f) := by
      have he := LinearMap.congr_fun hd (scalarDilation (t ^ 2)⁻¹ f)
      have hf : scalarDilation (t ^ 2) (scalarDilation (t ^ 2)⁻¹ f) = f := by
        ext y
        rw [scalarDilation_apply, scalarDilation_apply, inv_inv, smul_inv_smul]
      change d (scalarDilation (t ^ 2) (scalarDilation (t ^ 2)⁻¹ f)) = _ at he
      rw [hf] at he
      exact he
    apply sub_eq_zero.mpr
    apply LinearMap.ext
    intro f
    change d (pairingFourierSB ψ hs hn dY (scalarDilation (t ^ 2) f)) =
      (a / c) * d (pairingFourierSB ψ hs hn dY f)
    rw [pairingFourierSB_scalarDilation, d.map_smul_of_tower, NNReal.smul_def, Complex.real_smul,
      hj, hinv (pairingFourierSB ψ hs hn dY f), ← mul_assoc, div_mul_cancel₀ _ hcz]

private theorem density_step (hh : ConicHoweStatement) (hdesc : ConicDescentStatement)
    (hext : ConeExtensionStatement) (hrad : HasCentralRadical F Y) (hβ : β.lieInvariant Y)
    (ih : ∀ (H : Type) [LieRing H] [LieAlgebra F H] [FiniteDimensional F H]
      [TopologicalSpace H] [IsModuleTopology F H] [IsTopologicalAddGroup H]
      [MeasurableSpace H] [BorelSpace H], Module.finrank F H < Module.finrank F Y →
      Criterion ψ H) (D : Distribution Y) (hD : InnerGerm F D)
    (hv : ConicTestVanishing (F := F) (pairingFourierSB ψ hs hn dY) (tripleCone Y) D) :
    DensityAt dY.measure D 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank F Y) with hzero | hpos
  · have := Module.finrank_zero_iff.mp hzero
    exact zero_dim dY D
  obtain ⟨t, ht⟩ : ∃ t : Fˣ, Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) := by
    let := LocalGalois.localNormedField F
    obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt_one F
    exact ⟨Units.mk0 a (norm_pos_iff.mp ha), tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha'⟩
  let p := t ^ 2
  have hp : Tendsto (fun n : ℕ => (p : F) ^ n) atTop (𝓝 0) := by
    simpa only [p, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2, zero_pow (by decide : 2 ≠ 0)]
      using ht.pow 2
  let P := dilates p D
  let A := pairingFourierSB ψ hs hn dY
  let R (n : ℕ) := (P n).comp A
  have hvan : ConicVanishing p (tripleCone Y) R :=
    hv p (fun n => p ^ n) hp (by simpa only [Units.val_pow_eq_pow_val] using hp)
  have hhowe : LocalHoweBounds (tripleCone Y) R :=
    hh hrad t ht R (levels ψ hs hn dY hp hβ hD) hvan
  let V := (tailKernel P).dualAnnihilator
  obtain ⟨hfin, d, hd, hmatch⟩ := restrict_match ψ hs hn dY hp D hhowe
  apply hmatch
  have hsupp (v : Distribution Y) (hv : v ∈ V) (f : SchwartzBruhat Y)
      (hf : ∀ x ∈ tripleCone Y, f x = 0) : v (A f) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hv (A f) (hhowe.1 f hf)
  have hsym (v : Distribution Y) (hv : v ∈ V) := symmetries ψ hs hn dY hp hβ hD hv
  have hdes (v : Distribution Y) (hv : v ∈ V) :=
    hdesc ψ hs hn dY hrad hβ ih v (hsym v hv).1 (hsupp v hv)
  by_cases hcent : center F Y = ⊥
  case neg => exact (hdes d hd).1 hcent
  let B := (scalarDilation p (A := Y)).toLinearMap
  have htV (v : Distribution Y) (hv : v ∈ V) : B.dualMap v ∈ V := by
    rw [show V = (tailKernel P).dualAnnihilator from rfl, Submodule.mem_dualAnnihilator]
    intro f hf
    exact (Submodule.mem_dualAnnihilator _).mp hv (B f)
      ((tailKernel_shift P B (dilates_shift p D) f).mpr hf)
  have := t2Space_of_finiteDimensional F Y
  have hle : V ≤ regularDistributions dY.measure := by
    refine spectral_le V _ B.dualMap htV (‖dilationRadius t‖ ^ Module.finrank F Y) ?_ ?_
    · intro c hc v hv hdiff
      exact (hext dY hrad hcent hpos t ht c hc v (hsym v hv).1).1 ((hdes v hv).2 hcent) hdiff
    · intro c hc v hv he
      obtain ⟨b, hb, hzero⟩ := dual_step ψ hs hn dY t c hc v he
      have hz : v.comp A = 0 :=
        (hext dY hrad hcent hpos t ht b hb (v.comp A) (hsym v hv).2).2 (hsupp v hv) hzero
      apply LinearMap.ext
      intro f
      obtain ⟨u, rfl⟩ := onto ψ hs hn dY f
      exact LinearMap.congr_fun hz u
  exact hle hd 0

end ConicGerm

open ConicGerm

theorem conicGermReduction : ConicGermReductionStatement := by
  intro hh hdesc hext F _ _ _ _ _ ψ
  have step (n : ℕ) : ∀ (Y : Type) [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
      [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
      [MeasurableSpace Y] [BorelSpace Y], Module.finrank F Y = n → Criterion ψ Y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Y _ _ _ _ _ _ _ _ he β hs hn dY hrad hβ
      apply density_step ψ hs hn dY hh hdesc hext hrad hβ
      intro H _ _ _ _ _ _ _ _ hlt
      exact ih _ (hlt.trans_eq he) H rfl
  intro Y _ _ _ _ _ _ _ _
  exact step _ Y rfl

end Langlands.Endoscopy.LieTrace
