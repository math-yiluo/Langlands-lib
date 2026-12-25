import Langlands.Endoscopy.Tempered.ConicCharacterStatement
import Langlands.Endoscopy.Tempered.ConicTranslationProof
import Langlands.Representation.Unitary.CornerFormGluing
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Character.SeparationProof

/-! # Killing a spanning orbit by right translation -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u v
namespace ConicCharacter

/-- Right translation detects zero on each orbit vector. -/
theorem integrated_zero {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : IsSmooth π) (hirr : π.IsIrreducible) {v : V} (hv : v ≠ 0)
    (b : SchwartzBruhat G)
    (h : ∀ g : G, ∃ k : G, π k v = v ∧ ∃ r : ℂ, r ≠ 1 ∧
      ∀ j : G, b (j * (g * k * g⁻¹)) = r * b j) :
    Hecke.integratedAction μ π hπ b = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← span_range_orbit_eq_top hirr hv, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk, r, hr, he⟩ := h g
  let t := g * k * g⁻¹
  have ht : π t (π g v) = π g v := by
    rw [← Module.End.mul_apply, ← map_mul, show t * g = g * k by
      rw [show t = g * k * g⁻¹ from rfl, inv_mul_cancel_right], map_mul, Module.End.mul_apply, hk]
  have ht' : π t⁻¹ (π g v) = π g v := by
    calc
      _ = π t⁻¹ (π t (π g v)) := congrArg (π t⁻¹) ht.symm
      _ = π g v := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have htr : Hecke.TestFunction.rightTranslate t b = r • b := Subtype.ext (funext he)
  have hact := Hecke.integratedAction_rightTranslate_of_isMulRightInvariant μ π hπ t b (π g v)
  rw [ht', htr, map_smul, LinearMap.smul_apply] at hact
  have hzero : (r - 1) • Hecke.integratedAction μ π hπ b (π g v) = 0 := by
    rw [sub_smul, one_smul, hact, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hr)

end ConicCharacter

/-- Vanishing on all the dilated cosets in a fixed compact set off the fiber. -/
theorem conicCharacter : ConicCharacterStatement.{g,u,v} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ μ _ _
    V _ _ π hπ _ _ _ Z _ _ χ p e a hχ hχg hβ he heq hp ha hirr Q hQ
  have := CharacterSeparation.nontrivial_of_isIrreducible hirr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨J, hj⟩ := hπ.1 v
  have hnear : e.source ∩ e ⁻¹' (J : Set G) ∈ 𝓝 (0 : Y) := by
    refine inter_mem (e.open_source.mem_nhds he.1) ((e.continuousAt he.1).preimage_mem_nhds ?_)
    rw [he.2.1]
    exact J.isOpen.mem_nhds J.one_mem
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨W, hwc, hwo, hw⟩ := CompactOpenExhaustion.exists_subset _ hnear
  intro C hc hdis M hmo hmc
  filter_upwards [conicTranslation ψ hs hn dY χ p e a hχ hχg hβ he heq hp ha C hc hdis
    M W hmo hmc hwo hwc (fun _ hy => (hw hy).1)] with n htrans
  intro h x hx
  obtain ⟨φ, b, hb, ⟨c, hc', hf⟩, hmove⟩ := htrans h x hx
  have hzero : Character.finiteRankIntegratedAction μ π hπ b = 0 := by
    refine Subtype.ext (ConicCharacter.integrated_zero μ π hπ.1 hirr hv b ?_)
    intro g
    obtain ⟨w, hw', h⟩ := hmove g
    exact ⟨e w, hj ⟨e w, (hw hw').2⟩, h⟩
  have H := hQ φ b hb
  rw [Character.distribution_apply, hzero, map_zero, hf, map_smul, smul_eq_mul] at H
  exact (mul_eq_zero.mp H.symm).resolve_left hc'

end Langlands.Endoscopy.Tempered
