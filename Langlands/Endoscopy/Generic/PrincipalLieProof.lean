import Langlands.Endoscopy.Generic.PrincipalLie
import Langlands.Endoscopy.Tempered.CosetTransferProof
import Langlands.Endoscopy.Tempered.RegularRayProof

/-! # The common limit on intermediate tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Tempered
open scoped _root_.Topology

universe g h k i j o p l m r s z

set_option maxHeartbeats 800000 in
theorem principalLie : PrincipalLieStatement.{g,h,k,i,j,o,p,l,m,r,s,z} := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ μ K _ _ _ _ _ η H _ _ _ _ _ _ _ ν
    X _ _ _ _ _ _ _ _ _ _ Z _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ _ _
    dX _ eX hX dZ _ eZ hZ dY _ eY hY I J O _ P _ D D' γ Δ R S A B B' C
    b b' χ χ' r₀ s₀ t hv hi hv' hi' hD hD' ht hn hA hC hr std nst T T' T''
  let := IsModuleTopology.isTopologicalAddGroup F X
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := compactOpenExhaustion_of_finiteDimensional F X
  let := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨hex, hft⟩ := cosetTransfer A B dX hX dZ hZ γ hv hi
  obtain ⟨hex', hft'⟩ := cosetTransfer B' C dZ hZ dY hY 1 hv' hi'
  have hf : ∀ z y, nst z y → nst (T' z) (T'' y) := by
    intro z y h
    simpa only [one_smul] using hft' z y h
  refine ⟨hex, hex', hft, hf, ?_⟩
  obtain ⟨hc, hinv, hcone, hs, hl⟩ := hD
  obtain ⟨hc', hinv', hcone', hs', hl'⟩ := hD'
  have ha := regularRay (A r₀) D t Δ χ ht hn hc hinv hcone hs hl hA
  have hy := regularRay (C s₀) D' t (fun _ => 1) χ' ht hn hc' hinv' hcone' hs' hl' hC
  simp only [one_mul] at hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr
  have hw (n : ℕ) : ∃ L : Distribution Z, N ≤ n →
      (∀ x z, std x z → L z = (A r₀).ray D.dim t n x) ∧
      (∀ z y, nst z y → L z = (C s₀).ray D'.dim t n y) := by
    by_cases h : N ≤ n
    · obtain ⟨r, s, a, c, h₁, h₂, h₃⟩ := hN n h
      refine ⟨a • (B r).value, fun _ => ⟨?_, ?_⟩⟩
      · intro x z hx
        rw [h₁, LinearMap.smul_apply, LinearMap.smul_apply, hx r]
      · intro z y hz
        rw [h₂, h₃, LinearMap.smul_apply, LinearMap.smul_apply, hz s]
    exact ⟨0, fun h' => (h h').elim⟩
  choose L hL using hw
  choose Y₀ hY₀ using hex'
  let f := fun z => ∑ j, D'.regular j (Y₀ z)
  have hlim (z y) (h : nst z y) :
      Tendsto (fun n => L n z) atTop (𝓝 (∑ j, D'.regular j y)) := by
    apply (hy y).congr'
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact ((hL n hn').2 z y h).symm
  have hlim' (z) : Tendsto (fun n => L n z) atTop (𝓝 (f z)) := hlim z _ (hY₀ z)
  let Λ : Distribution Z := linearMapOfTendsto f L (tendsto_pi_nhds.mpr hlim')
  have hΛ (z y) (h : nst z y) : Λ z = ∑ j, D'.regular j y :=
    tendsto_nhds_unique (hlim' z) (hlim z y h)
  refine ⟨Λ, ⟨hΛ, ?_, fun z y h => (hΛ _ _ (hf z y h)).symm⟩, ?_⟩
  · intro x z hx
    apply tendsto_nhds_unique_of_eventuallyEq (hlim' z) (ha x)
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact (hL n hn').1 x z hx
  · intro Λ' hΛ'
    apply LinearMap.ext
    intro z
    exact (hΛ'.1 z _ (hY₀ z)).trans (hΛ z _ (hY₀ z)).symm

end Langlands.Endoscopy.Generic
