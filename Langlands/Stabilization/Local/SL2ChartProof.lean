import Langlands.Stabilization.Local.SL2Chart
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Separating split regular masses and realizing the spherical line -/

noncomputable section
open MeasureTheory Topology Classical
namespace Langlands.Stabilization.Local.SL2Check
open HarmonicAnalysis Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm
attribute [local instance] intsMeasurable intsBorel

private theorem height_point : degree t = 0 := by
  have h : ‖(t : ℚ_[3])‖ = 1 := by
    change ‖(2 : ℚ_[3])‖ = 1
    simpa using (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)
  have he : (↑(3 : ℕ) : ℝ) ^ degree t = (↑(3 : ℕ) : ℝ) ^ (0 : ℤ) := by
    rw [degree, ← Padic.norm_eq_zpow_neg_valuation t.ne_zero, h, zpow_zero]
  exact (zpow_right_inj₀ (by norm_num) (by norm_num)).mp he

private theorem mass (h : ShellStatement) : volumeAt point = 1 := by
  obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := h
  have : IsProbabilityMeasure dy := by
    constructor
    exact Measure.addHaarMeasure_self (K₀ := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩)
  have hv (y : ℤ_[3]) : spherical (orbitPoint point y) = 1 := by
    have hy : slice y ∈ K := (hs _).mpr (by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one y)
    exact Set.indicator_of_mem hy (fun _ => (1 : ℂ))
  simp [volumeAt, hv]

private theorem independent : LinearIndependent ℂ delta := by
  have : TotallyDisconnectedSpace T := torus.td
  refine linearIndependent_iff'.mpr fun s c hc u hu => ?_
  let A := Subtype.val '' (↑(s.erase u) : Set Regular)
  have hA : IsClosed A := ((s.erase u).finite_toSet.image Subtype.val).isClosed
  have hnot : u.val ∉ A := by
    rintro ⟨v, hv, he⟩
    obtain rfl := Subtype.ext he
    exact Finset.notMem_erase _ _ hv
  obtain ⟨U, hUc, hU, huU, hUA⟩ := exists_compact_clopen (hA.isOpen_compl.mem_nhds hnot)
  let φ : SchwartzBruhat T := ⟨U.indicator (fun _ => 1),
    (LocallyConstant.charFn ℂ hU).isLocallyConstant,
    HasCompactSupport.intro hUc fun _ hx => Set.indicator_of_notMem hx _⟩
  let q := torus.orb.compact.classOf φ
  have he : (∑ v ∈ s, c v * φ v.val) = 0 := by
    have heval := LinearMap.congr_fun hc q
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at heval
    exact heval
  rw [Finset.sum_eq_single_of_mem u hu] at he
  · change c u * U.indicator (fun _ => (1 : ℂ)) u.val = 0 at he
    simpa [Set.indicator_of_mem huU] using he
  · intro v hv hvu
    have h : v.val ∉ U := fun hvU => hUA hvU ⟨v, Finset.mem_erase.mpr ⟨hvu, hv⟩, rfl⟩
    exact mul_eq_zero_of_right _ (Set.indicator_of_notMem h (fun _ => (1 : ℂ)))

private theorem source_eval (h : ShellStatement) (c : ℂ) :
    source.eval point (source.classOf c) = c := by
  change volumeAt point * c = c
  rw [mass h, one_mul]

theorem chart : ChartStatement := by
  intro h
  refine ⟨height_point, mass h, ?_, ?_, independent, ?_⟩
  · obtain ⟨_, _, _, _, ⟨f, hf⟩, _⟩ := h
    intro c
    refine ⟨c • f, fun g => ?_⟩
    change c * f g = _
    rw [hf]
  · intro a b hab
    exact (source_eval h a).symm.trans ((congrArg (source.eval point) hab).trans (source_eval h b))
  · intro v u c
    let p := Finsupp.linearCombination ℂ delta
    have he : p (Finsupp.single u 1) = delta u := by simp [p]
    have hi : LinearMap.ker p = ⊥ := LinearMap.ker_eq_bot.mpr
      independent.finsuppLinearCombination_injective
    change Finsupp.linearCombination ℂ v (p.leftInverse (delta u)) *
      source.eval point (source.classOf c) = _
    rw [← he, LinearMap.leftInverse_apply_of_inj hi, source_eval h]
    simp [mul_comm]

end Langlands.Stabilization.Local.SL2Check
