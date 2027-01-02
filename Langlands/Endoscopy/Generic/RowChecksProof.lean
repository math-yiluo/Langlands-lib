import Langlands.Endoscopy.Generic.RowChecks
import Langlands.Endoscopy.Generic.OrbitCalibrationProof
import Langlands.Analysis.Local.QuotientMass
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

/-! # Detecting a finite row relation orbit by orbit -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Tempered MulAction
  QuotientIntegration ActionOrbital Hecke.TestFunction
open scoped _root_.Topology ENNReal

universe g y i

namespace RowChecks

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {Y : Type y} [TopologicalSpace Y] [MulAction G Y]

private theorem off (A : OrbitTerm μ Y) {U : Set Y} (ho : IsClopen U) (hc : IsCompact U)
    (hd : Disjoint U (orbit G A.x)) : A.integral (characteristic ho hc) = 0 := by
  let := A.space
  change (∫ q, orbitFunction G A.x (characteristic ho hc) q ∂A.ν) = 0
  have hz : orbitFunction G A.x (characteristic ho hc) = fun _ => (0 : ℂ) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ j =>
      change U.indicator (fun _ => (1 : ℂ)) (j⁻¹ • A.x) = 0
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp hd h (mem_orbit _ _)) _
  rw [hz, integral_zero]

private theorem onSet [ContinuousSMul G Y] (A : OrbitTerm μ Y) {U : Set Y}
    (ho : IsClopen U) (hc : IsCompact U) (hx : A.x ∈ U) :
    A.integral (characteristic ho hc) ≠ 0 := by
  let := A.space
  let := A.borel
  obtain ⟨_,_,_,ds,_,_,hν⟩ := A.compatible
  have : A.ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  let H := stabilizer G A.x
  let p := orbitFunction G A.x id
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    exact continuous_inv.smul (continuous_const (y := A.x))
  have hu := ho.isOpen.preimage hp
  have hne : (p ⁻¹' U).Nonempty := by
    refine ⟨leftQuotientMap H 1, ?_⟩
    change (1 : G)⁻¹ • A.x ∈ U
    rwa [inv_one, one_smul]
  have he : orbitFunction G A.x (characteristic ho hc) =
      (p ⁻¹' U).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ j =>
      change U.indicator (fun _ => (1 : ℂ)) (j⁻¹ • A.x) = _
      by_cases h : j⁻¹ • A.x ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ p ⁻¹' U from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ p ⁻¹' U from h)]
  have hfin : A.ν (p ⁻¹' U) < ∞ := by
    have hi := A.integrable (characteristic ho hc)
    rw [he, integrable_indicator_iff hu.measurableSet, integrableOn_const_iff] at hi
    simpa using hi
  have hn : A.ν.real (p ⁻¹' U) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(hu.measure_pos A.ν hne).ne', hfin.ne⟩
  change (∫ q, orbitFunction G A.x (characteristic ho hc) q ∂A.ν) ≠ 0
  rw [he, integral_indicator_const _ hu.measurableSet, Complex.real_smul, mul_one]
  exact_mod_cast hn

variable [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant] [T2Space Y] [ContinuousSMul G Y]

private theorem cross (A B : OrbitTerm μ Y) (h : orbit G A.x = orbit G B.x)
    (f χ : SchwartzBruhat Y) : A.integral f * B.integral χ = A.integral χ * B.integral f := by
  obtain ⟨j,hj⟩ := mem_orbit_iff.mp (orbit_eq_iff.mp h)
  obtain ⟨d,_,hd⟩ := orbitCalibration A B (ContinuousMulEquiv.refl G) j⁻¹ id
    (show μ.map id = μ from Measure.map_id) Function.injective_id (fun _ => rfl)
    (by rw [inv_inv]; exact hj.symm)
  rw [(hd f f (fun _ _ => rfl)).1, (hd χ χ (fun _ _ => rfl)).1]
  exact mul_right_comm _ _ _

private theorem cancel {I : Type i} [Fintype I] (R : I → OrbitRow μ Y) (a : I → ℂ)
    (check : RowChecks R a) (f : SchwartzBruhat Y) : ∑ i, a i * (R i).value f = 0 := by
  classical
  let W := Σ i, Fin (R i).count
  let A : W → OrbitTerm μ Y := fun w => (R w.1).term w.2
  let p : W → Set Y := fun w => orbit G (A w).x
  let b (w : W) := a w.1 * (A w).weight
  let F (φ : SchwartzBruhat Y) (w : W) := b w * (A w).integral φ
  have flat (φ : SchwartzBruhat Y) : ∑ i, a i * (R i).value φ = ∑ w : W, F φ w := by
    simp only [W, Fintype.sum_sigma, F, b, A, OrbitRow.value, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hp : ∀ w ∈ Finset.univ, p w ∈ Finset.univ.image p :=
    fun _ hw => Finset.mem_image_of_mem p hw
  rw [flat, ← Finset.sum_fiberwise_of_maps_to hp]
  apply Finset.sum_eq_zero
  intro O hO
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hO
  obtain ⟨U,ho,hc,hx,hsep,hcheck⟩ := check v.1 v.2
  let χ := characteristic ho hc
  have hz : ∑ w with p w = p v, F χ w = 0 := by
    rw [flat] at hcheck
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) hcheck
    intro w hw hn
    have hne : (A v).x ∉ orbit G (A w).x := fun h =>
      hn (Finset.mem_filter.mpr ⟨hw, (orbit_eq_iff.mpr h).symm⟩)
    exact mul_eq_zero_of_right _ (off (A w) ho hc (hsep w.1 w.2 hne))
  apply mul_right_cancel₀ (onSet (A v) ho hc hx)
  rw [zero_mul, ← zero_mul ((A v).integral f), ← hz, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  change b w * (A w).integral f * (A v).integral χ = b w * (A w).integral χ * (A v).integral f
  simp only [mul_assoc, cross (A w) (A v) (Finset.mem_filter.mp hw).2 f χ]

end RowChecks

/-- Separating indicator checks give the full linear relation. For closed
orbits there is a basis of such separating neighborhoods. -/
theorem rowChecks : RowChecksStatement.{g,y,i} := by
  intro G _ _ _ _ _ _ _ μ _ _ Y _ _ _ _ _ _ I _ R a
  refine ⟨RowChecks.cancel R a, fun hclosed => ?_⟩
  suffices h : ∀ i k, ∀ V ∈ 𝓝 ((R i).term k).x, ∃ U : Set Y, U ⊆ V ∧ IsClopen U ∧
      IsCompact U ∧ ((R i).term k).x ∈ U ∧ ∀ j l, ((R i).term k).x ∉ orbit G ((R j).term l).x →
        Disjoint U (orbit G ((R j).term l).x) by
    refine ⟨h, RowChecks.cancel R a, fun hz i k => ?_⟩
    obtain ⟨U,_,ho,hc,hx,hsep⟩ := h i k _ Filter.univ_mem
    exact ⟨U,ho,hc,hx,hsep,hz _⟩
  intro i k V hV
  let x := ((R i).term k).x
  let O (j : I) (l : Fin (R j).count) := orbit G ((R j).term l).x
  have h : (⋂ j, ⋂ l, ⋂ (_ : x ∉ O j l), (O j l)ᶜ) ∈ 𝓝 x :=
    Filter.iInter_mem.mpr fun j => Filter.iInter_mem.mpr fun l =>
      Filter.iInter_mem'.mpr fun hx => (hclosed j l).isOpen_compl.mem_nhds hx
  obtain ⟨U,hc,ho,hx,hs⟩ := exists_compact_clopen (Filter.inter_mem hV h)
  refine ⟨U,fun y hy => (hs hy).1,ho,hc,hx,fun j l hn => Set.disjoint_left.mpr ?_⟩
  intro y hy
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (hs hy).2 j) l) hn

end Langlands.Endoscopy.Generic
