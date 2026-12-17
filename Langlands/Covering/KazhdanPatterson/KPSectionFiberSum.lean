import Langlands.Analysis.HilbertSchmidtIdealProof
import Langlands.Covering.KazhdanPatterson.KPSectionRestrictedMoments

/-! # Finite fiber sums for the initial power at a finite level -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
namespace Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
open HarmonicAnalysis Hecke Analysis Analysis.OperatorIdeals TraceFormula.IsotypicTrace
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {G B E : Type*} [Group G] [Group B] [Group E]
  [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)
  [Fintype q.hom.ker]

/-- Sum a product test along the finite fibers of the assembly map. -/
def fiberSum (f : G → ℂ) (g : B → ℂ) (y : E) : ℂ :=
  ∑ i : q.hom.ker, f (i.val.1 * (q.onto y).choose.1) * g (i.val.2 * (q.onto y).choose.2)

theorem fiberSum_apply (f : G → ℂ) (g : B → ℂ) (p : G × B) :
    q.fiberSum f g (q.hom p) = ∑ i : q.hom.ker, f (i.val.1 * p.1) * g (i.val.2 * p.2) := by
  let t := (q.onto (q.hom p)).choose
  have ht : q.hom t = q.hom p := (q.onto (q.hom p)).choose_spec
  let d : q.hom.ker := ⟨t * p⁻¹, by rw [MonoidHom.mem_ker,map_mul,map_inv,ht,mul_inv_cancel]⟩
  apply Fintype.sum_equiv (Equiv.mulRight d)
  intro i
  change f (i.val.1 * t.1) * g (i.val.2 * t.2) =
    f ((i.val.1 * (t.1 * p.1⁻¹)) * p.1) * g ((i.val.2 * (t.2 * p.2⁻¹)) * p.2)
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem fiberSum_compact [T2Space E] {f : G → ℂ} {g : B → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) : HasCompactSupport (q.fiberSum f g) := by
  apply HasCompactSupport.of_support_subset_isCompact ((hf.isCompact.prod hg.isCompact).image
    q.proper.continuous)
  intro y hy
  obtain ⟨p,rfl⟩ := q.onto y
  rw [Function.mem_support,q.fiberSum_apply] at hy
  by_contra h
  apply hy
  apply Finset.sum_eq_zero
  intro i _
  by_contra hne
  have h' : q.hom (i.val * p) = q.hom p := by rw [map_mul,MonoidHom.mem_ker.mp i.property,one_mul]
  exact h ⟨i.val * p,⟨subset_tsupport f (left_ne_zero_of_mul hne),
    subset_tsupport g (right_ne_zero_of_mul hne)⟩,h'⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup B]

theorem fiberSum_continuous {f : G → ℂ} {g : B → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (q.fiberSum f g) := by
  apply (q.proper.isClosedMap.isQuotientMap q.proper.continuous q.onto).continuous_iff.mpr
  simp only [Function.comp_def,q.fiberSum_apply]
  exact continuous_finsetSum _ fun i _ => (hf.comp (continuous_const.mul continuous_fst)).mul
    (hg.comp (continuous_const.mul continuous_snd))

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [LocallyCompactSpace B]
  [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
  [SecondCountableTopology E] [LocallyCompactSpace E]
  (μ : Measure G) (ν : Measure B) (η : Measure E) [IsHaarMeasure μ] [IsHaarMeasure ν]
  [IsHaarMeasure η] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : E →* (H →L[ℂ] H)) (hn : ∀ y x, ‖ρ y x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun y => ρ y x)

include hn hc in
theorem fiberSum_integral (f : G → ℂ) (g : B → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable f μ) (hj : Integrable g ν) (x : H) :
    (q.scale μ ν η : ℂ) • (∫ y, q.fiberSum f g y • ρ y x ∂η) =
      (Fintype.card q.hom.ker : ℂ) •
        (∫ b, g b • ρ (q.finite b) (∫ a, f a • ρ (q.arch a) x ∂μ) ∂ν) := by
  let := q.haar μ ν
  let I : E → H := fun y => q.fiberSum f g y • ρ y x
  have hI : Continuous I := (q.fiberSum_continuous hf hg).smul (hc x)
  have hmap : (∫ p, I (q.hom p) ∂μ.prod ν) = (q.scale μ ν η : ℂ) • ∫ y, I y ∂η := by
    rw [← integral_map q.proper.continuous.measurable.aemeasurable hI.aestronglyMeasurable,
      isMulLeftInvariant_eq_smul ((μ.prod ν).map q.hom) η,integral_smul_nnreal_measure,
      NNReal.smul_def,Complex.coe_smul]
    rfl
  let J (p : G × B) := (f p.1 * g p.2) • ρ (q.hom p) x
  have hJ : Integrable J (μ.prod ν) := isometricActionIntegrand_integrable (μ.prod ν) (ρ.comp q.hom)
    (fun p => hn (q.hom p)) (fun v => ((hc v).comp q.proper.continuous).aestronglyMeasurable)
    _ (hi.mul_prod hj) x
  have he (p : G × B) : I (q.hom p) = ∑ i : q.hom.ker, J (i.val * p) := by
    unfold I
    rw [q.fiberSum_apply,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [J,map_mul,MonoidHom.mem_ker.mp i.property,one_mul,Prod.fst_mul,Prod.snd_mul]
  change (q.scale μ ν η : ℂ) • (∫ y, I y ∂η) = _
  rw [← hmap]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hJ.comp_mul_left i.val)]
  simp only [integral_mul_left_eq_self,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  rw [integral_prod_symm _ hJ]
  apply integral_congr_ae
  filter_upwards with b
  have hA := isometricActionIntegrand_integrable μ (ρ.comp q.arch)
    (fun a => hn (q.arch a)) (fun v => ((hc v).comp q.continuous_arch).aestronglyMeasurable)
    f hi x
  simp only [MonoidHom.comp_apply] at hA
  rw [← (ρ (q.finite b)).integral_comp_comm hA,← integral_smul]
  apply integral_congr_ae
  filter_upwards with a
  dsimp only [J]
  rw [← q.mul,map_mul,map_smul,smul_smul,mul_comm (g b)]
  rfl

variable [T2Space G] {F : ℕ → G → ℂ} {c : ℝ} (h : IsScaledPowerFamily μ F c)
  (D : Submodule ℂ H) [CompleteSpace D] (hd : ∀ y, ∀ x ∈ D, ρ y x ∈ D)
local notation "R" => restrictAction ρ D hd
local notation "sn" => (fun y (x : D) => hn y x.val)
local notation "sc" => (fun (x : D) => (hc x.val).subtype_mk (fun y => hd y x.val x.property))

/-- Smoothing for the global fiber sums suffices at all compact open levels.
The ambient integral need only agree on vectors of the subspace. -/
theorem levelSmoothing_of_fiberSum
    (hs : ∀ (U : OpenSubgroup B) (hU : IsCompact (U : Set B)) (T : D →L[ℂ] D),
      (∀ x : D, (T x : H) = ∫ y, q.fiberSum (F 0) (HeckeAlgebra.normalizedIndicator ν U hU) y •
        ρ y x.val ∂η) → IsHilbertSchmidt T) : q.HasLevelSmoothing μ ν ρ hn hc h D hd := by
  intro U hU
  let g := HeckeAlgebra.normalizedIndicator ν U hU
  let b := HeckeAlgebra.toTestFunction ν g
  have hb : Continuous (g : B → ℂ) := b.locallyConstant.continuous
  let k := q.fiberSum (F 0) g
  have hk : Continuous k := q.fiberSum_continuous h.2.1 hb
  have hi : Integrable k η := hk.integrable_of_hasCompactSupport
    (q.fiberSum_compact h.2.2.1 b.hasCompactSupport)
  let T := integratedIsometricAction η R sn (fun x => (sc x).aestronglyMeasurable) k hi
  have ht : IsHilbertSchmidt T := by
    apply hs U hU
    intro x
    have hint := isometricActionIntegrand_integrable η R sn (fun v => (sc v).aestronglyMeasurable)
      k hi x
    change D.subtypeL (∫ y, k y • R y x ∂η) = _
    rw [← D.subtypeL.integral_comp_comm hint]
    rfl
  have he : (q.scale μ ν η : ℂ) • T = (Fintype.card q.hom.ker : ℂ) •
      q.levelAction μ ν R sn sc U hU h 0 := by
    ext1 x
    exact q.fiberSum_integral μ ν η R sn sc (F 0) g h.2.1 hb (h.integrable 0)
      (b.integrable ν) x
  have hnz : (Fintype.card q.hom.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' := isHilbertSchmidt_smul (q.scale μ ν η : ℂ) _ ht
  rw [he] at h'
  simpa only [inv_smul_smul₀ hnz] using isHilbertSchmidt_smul (Fintype.card q.hom.ker : ℂ)⁻¹ _ h'

end Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
