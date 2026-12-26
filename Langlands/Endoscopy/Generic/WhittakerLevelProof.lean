import Langlands.Endoscopy.Generic.WhittakerLevel
import Langlands.Endoscopy.Generic.TwistedLatticeProof
import Langlands.Endoscopy.Tempered.WhittakerFiltrationProof

/-! # The deep phase controls the quadratic conductor -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter Tempered Set Metric
open scoped Pointwise _root_.Topology Asymptotics
universe g w

theorem whittakerLevel : WhittakerLevelStatement.{g,w} := by
  intro F _ _ E _ _ G _ _ _ _ _ μ e L W t N _ ρ hc ho hw ht hO
  obtain ⟨d,hd,hO'⟩ := hO.exists_pos
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hw (ho.mem_nhds L.zero_mem))
  let u := Units.mk0 (2 : F) two_ne_zero
  have h2 : u • (L : Set E) ∈ 𝓝 (0 : E) :=
    (ho.smul u).mem_nhds ⟨0,L.zero_mem,smul_zero _⟩
  refine ⟨r / d,div_pos hr hd,?_⟩
  filter_upwards [TwistedLattice.shrink hc ht hO'.bound,TwistedLattice.shrink hc ht h2]
    with n hn h2n
  intro B U Q χ K a M Z J b α hu hq hχ hcoord hα
  obtain ⟨C,hK,hfact,hchart⟩ := hcoord.compactType μ hu hq hχ
  obtain ⟨hphase,_,hdetect⟩ := bracketPhase C a e B M Z J b α hchart
  refine ⟨C,hK,hfact,hphase,?_,?_⟩
  · intro k hk
    let x := MulAut.conj a
    have hmem : a * x.symm k * a⁻¹ ∈ C.K := by
      change x (x.symm k) ∈ C.K
      rw [x.apply_symm_apply]
      exact k.property
    obtain ⟨v,hv,heq⟩ := (hchart.image _).mp hmem
    have hv' : v ∈ t n • (L : Set E) := mem_smul_set_iff_inv_smul_mem.mpr hv
    have hnorm : ‖v‖ ≤ r * ‖(t n : F)‖ ^ 2 := by
      have h : ‖v‖ ≤ d * ‖ρ (e v) - 1‖ := hn hv'
      rw [heq] at h
      refine h.trans ((mul_le_mul_of_nonneg_left hk hd.le).trans_eq ?_)
      rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
    let w := ((t n : F)^2)⁻¹ • v
    have hw' : w ∈ W ∩ (L : Set E) := by
      apply hball
      rw [mem_closedBall,dist_zero_right]
      unfold w
      rw [norm_smul,norm_inv,norm_pow,inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (t n).ne_zero) _),
        mul_comm]
      exact hnorm
    have hvw : (t n : F)^2 • w = v := smul_inv_smul₀ (pow_ne_zero 2 (t n).ne_zero) v
    have hvα : α v = 1 := hvw ▸ hα w hw'.1
    have hdeep : ∃ l ∈ B, v - (l + l) ∈ Z := by
      obtain ⟨z,hz,hzt⟩ := h2n (show t n • w ∈ t n • (L : Set E) from ⟨_,hw'.2,rfl⟩)
      have he : z + z = (t n : F) • w := by
        rw [← two_smul F z]
        exact hzt
      refine ⟨(t n : F) • z,mem_smul_set_iff_inv_smul_mem.mp
        (show t n • z ∈ t n • (L : Set E) from ⟨_,hz,rfl⟩),?_⟩
      rw [← smul_add,he,smul_smul,← sq,hvw,sub_self]
      exact Z.zero_mem
    have he : k.val = a * e v * a⁻¹ := by
      rw [heq]
      exact (x.apply_symm_apply _).symm
    have h := (hchart.deep v hv hdeep k he).trans hvα
    exact inv_eq_one.mp h
  · intro q hq' hz v hv hfix hi
    obtain ⟨m,hm,heq⟩ := hchart.half _ hv
    have h : m = v := by
      rw [← two_smul F m,← two_smul F v] at heq
      exact smul_right_injective E (two_ne_zero : (2 : F) ≠ 0) heq
    exact hdetect q hq' hz v (h ▸ hm) hfix hi

end Langlands.Endoscopy.Generic
