import Langlands.Endoscopy.Tempered.AdjointSlicesStatement
import Langlands.Endoscopy.Tempered.SectionSlicesProof
import Langlands.Endoscopy.Tempered.TransverseSectionProof
import Langlands.Endoscopy.Tempered.RaySectionProof
import Langlands.Endoscopy.Tempered.FrameMassProof
import Mathlib.Analysis.Normed.Ring.Units

/-! # Regular slices from a transverse section and centralizer coordinates -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter NormedSpace

namespace AdjointSlices

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    [CompleteSpace F] {R : Type*} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R]
    [FiniteDimensional F R]

include F in
omit [IsUltrametricDist F] [CompleteSpace R] in
private theorem exp_conj (u : Rˣ) (z : R) :
    exp (↑u * z * ↑u⁻¹) = ↑u * exp z * ↑u⁻¹ := by
  have h := UnitConjugation.map_exp_sub_one
    (MulSemiringAction.toAlgEquiv F R (ConjAct.toConjAct u)) z
  rw [map_sub, map_one, sub_left_inj] at h
  exact h.symm

include F in
/-- On a fixed neighborhood of zero, taking the exponential preserves the
whole centralizer. It suffices to test commutation by units near one. -/
theorem exp_centralizer : ∃ U : Set R, IsOpen U ∧ 0 ∈ U ∧
    ∀ z ∈ U, ∀ w : R, Commute (exp z) w ↔ Commute z w := by
  obtain ⟨E, hE, _, _, _, h⟩ := UnitConjugation.exponentialChart (F := F) (A := R)
    Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨E.source, E.open_source, hE, fun z hz w => ⟨fun hw => ?_, fun hw => hw.exp_left⟩⟩
  have hsmall : ∀ᶠ a : R in 𝓝 1, Commute a (exp z) → Commute a z := by
    have hm : map (Units.val : Rˣ → R) (𝓝 1) = 𝓝 1 :=
      Units.isOpenEmbedding_val.map_nhds_eq (1 : Rˣ)
    rw [← hm, eventually_map]
    have ht : Tendsto (fun u : Rˣ => ↑u * z * ↑u⁻¹) (𝓝 1) (𝓝 z) := by
      have hc : Continuous (fun u : Rˣ => ↑u * z * ↑u⁻¹) := by fun_prop
      simpa using hc.tendsto 1
    filter_upwards [ht.eventually (E.open_source.eventually_mem hz)] with u hu hcomm
    apply (Units.mul_inv_eq_iff_eq_mul u).mp
    apply E.injOn hu hz
    rw [h, h, exp_conj F, (Units.mul_inv_eq_iff_eq_mul u).mpr hcomm.eq]
  have ht : Tendsto (fun t : F => (1 : R) + t • w) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun t : F => (1 : R) + t • w) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set F)ᶜ))
  have hne : ∀ᶠ t : F in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht₀, htw⟩ := (hne.and (ht.eventually hsmall)).exists
  have hc := (htw ((Commute.one_left _).add_left (hw.symm.smul_left t))).eq
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    add_right_inj] at hc
  exact ((smul_right_injective R ht₀) hc).symm

private theorem restrictChart {G : Type*} [Group G] [TopologicalSpace G]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [MulAction G Y]
    (i : Y →L[F] R) (ρ : G →* R) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (hρ : Function.Injective ρ) (he : 0 ∈ e.source)
    (hexp : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹) :
    ∃ E : OpenPartialHomeomorph Y G, (⇑E : Y → G) = e ∧ 0 ∈ E.source ∧
      (∀ (u : G) z, z ∈ E.source → u • z ∈ E.source → E (u • z) = u * E z * u⁻¹) ∧
      ∀ w, ∀ z ∈ E.source, E z • w = w ↔ Commute (i z) (i w) := by
  obtain ⟨U, ho, h0, hu⟩ := exp_centralizer F (R := R)
  refine ⟨e.restrOpen (i ⁻¹' U) (ho.preimage i.continuous), rfl,
    ⟨he, show i 0 ∈ U by rwa [map_zero]⟩, ?_, ?_⟩
  · intro u z hz huz
    apply hρ
    change ρ (e (u • z)) = ρ (u * e z * u⁻¹)
    rw [map_mul, map_mul, hexp z hz.1, hexp _ huz.1, ha]
    exact exp_conj F (ρ.toHomUnits u) (i z)
  · intro w z hz
    change e z • w = w ↔ _
    rw [← hi.injective.eq_iff, ha, ← hu _ hz.2, ← hexp z hz.1]
    exact Units.mul_inv_eq_iff_eq_mul (ρ.toHomUnits (e z))

end AdjointSlices

theorem adjointSlices : AdjointSlicesStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ Y _ _ _ _ _ _ _ _ _ B _ _ _ _ _ _ db _
    R _ _ _ _ i ρ e χ C s L I O A D N Δ c a b _ X x hi hρ he he0 hexp ha
    hD hN hA hfix hχ hstep hx hX hb hcover hdiff hC hcoord hsmall hdet hmass hrow hwt
  obtain ⟨E, hE, hE0, heq, hstab⟩ :=
    AdjointSlices.restrictChart F i ρ e hi hρ he hexp ha
  refine sectionSlices A D s Δ N χ hD hN hA hχ
    (fun r t => (hx r).trans (hx t).symm)
    (fun n j l => (hX n j).trans (hX n l).symm) ?_
  intro r
  obtain ⟨d, q, hd, hq, hs, hker⟩ := hdiff r
  obtain ⟨η, hη, hcont, hright, hloc⟩ :=
    transverseSection i ρ e (x r) d χ q hi he he0 hexp ha hd hχ hq hs hker
  have ht : Tendsto b atTop (𝓝 (χ (x r))) := by rwa [hx]
  obtain ⟨hlim, j, hj⟩ := raySection X s (x r) χ η b (hfix r) hχ hstep hX ht hcover
    hη hcont hright ((hloc Set.univ univ_mem).mono fun _ ⟨k, _, hk⟩ => ⟨k, hk⟩)
  obtain ⟨m, hm⟩ := eventually_atTop.mp hj
  choose! g hg using hm
  let y := fun n => (s ^ 2) ^ n • ((g n)⁻¹ • X j)
  have hy : ∀ᶠ n in atTop, y n = η (b n) := eventually_atTop.mpr ⟨m, hg⟩
  have hyt : Tendsto y atTop (𝓝 (x r)) := hlim.congr' (hy.mono fun _ h => h.symm)
  have hw := hwt r j (mem_closure_of_tendsto hyt
    (.of_forall fun n => ⟨(n, g n), rfl⟩))
  obtain ⟨hinj, hcc, hcent⟩ := hC r
  have hcentral : ∀ᶠ w in 𝓝 (x r), ∀ z ∈ E.source, E z • w = w ↔ z ∈ (C w).range := by
    filter_upwards [hcent] with w hw' z hz
    exact (hstab w z hz).trans (hw' z)
  obtain ⟨hc, hν⟩ := hmass r
  obtain ⟨K, v, ho, hk, hv, hvol, hvol'⟩ :=
    frameMass db (N r) (A.term j) E C s D.dim g L (a j / c r) (c r)
      hE0 (by rw [hE, he0]) heq hcentral hinj hcc hyt
      (.of_forall fun n => hcoord n j (g n)) hsmall hdet hc
      (by rwa [hE]) (by rw [hE, div_mul_cancel₀ _ hc]; exact hrow j)
  refine ⟨K, η, j, a j / c r, v, ho, hk, hη, hloc K (ho.mem_nhds K.one_mem),
    ?_, hw, hv, hvol, ?_⟩
  · exact hlim.congr' (.of_forall fun n => congrArg η (hX n j).symm)
  · filter_upwards [hy, hvol'] with n hn hvn
    exact ⟨g n, hn.trans (congrArg η (hX n j).symm), hvn⟩

end Langlands.Endoscopy.Tempered
