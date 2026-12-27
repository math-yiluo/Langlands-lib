import Langlands.Endoscopy.EllipticSL2.RealConeTests
import Langlands.Endoscopy.EllipticSL2.RealConeStable
import Langlands.Endoscopy.TransferFactor.ArchCentralInterpolation

/-! # Interpolating central transfer from regular real elliptic rows -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra ContDiff Topology
open MeasureTheory Filter
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact
set_option autoImplicit false

variable {d : ℝ} [Fact (¬ IsSquare d)] {z₀ : Torus d}

/-- An endpoint sample takes two weighted cone integrals on the group side
and a multiple of evaluation on the torus side. -/
def endpoint (hz : z₀.val.val.im = 0) (p m c : ℂ) : groupTests ⊕ torusTests d → ℂ :=
  Sum.elim (fun f => p * form (re_sq hz) (by norm_num : (1 : ℝ) ^ 2 = 1) f +
    m * form (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1) f) (fun g => c * g.val z₀)

private theorem separate {S : Set (Torus d)} (h : z₀ ∉ closure S) :
    ∃ g : torusTests d, g.val z₀ = 1 ∧ ∀ z ∈ S, g.val z = 0 := by
  let e := fun z : Torus d => (z.val.val.re, z.val.val.im)
  have hi : Function.Injective e := by
    intro z w he
    exact Subtype.ext (Units.ext (QuadraticAlgebra.ext
      (congrArg Prod.fst he) (congrArg Prod.snd he)))
  have hk : IsCompact (e '' closure S) :=
    isClosed_closure.isCompact.image (coords_continuous d)
  have hu : (e '' closure S)ᶜ ∈ 𝓝 (e z₀) :=
    hk.isClosed.isOpen_compl.mem_nhds fun ⟨z,hz,he⟩ => h (hi he ▸ hz)
  obtain ⟨φ,hs,_,hd,_,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hu
  let g : torusTests d := ⟨fun z => (φ (e z) : ℂ), HasCompactSupport.of_compactSpace _,
    fun y => (φ y : ℂ), Complex.ofRealCLM.contDiff.comp hd, rfl⟩
  refine ⟨g, ?_, ?_⟩
  · change (φ (e z₀) : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  · intro z hz
    have hφ : e z ∉ tsupport φ := fun h' => hs h' ⟨z,subset_closure hz,rfl⟩
    change (φ (e z) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hφ, Complex.ofReal_zero]

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)

/-- Ordinary transfer sums and torus evaluations at the very same parameters. -/
def rows (S : Set (Torus d)) : groupTests ⊕ torusTests d → S → ℂ :=
  Sum.elim (fun f z => regularTransfer μ dt f.val AbsoluteValue.abs L t (-1) z.val)
    (fun g z => g.val z.val)

variable {S : Set (Torus d)} (hS : ∀ z ∈ S, z.val.val.im ≠ 0)
  (hz : z₀.val.val.im = 0) (p m c : ℂ)

include hS in
private theorem rows_transfer (f : groupTests) :
    rows μ dt L t S (.inl f) = rows μ dt L t S (.inr (testTransfer μ dt L t f)) := by
  funext z
  exact (testTransfer_regular μ dt L t f (hS z.val z.property)).symm

include hS in
theorem forced (h : Interpolates (rows μ dt L t S) (endpoint hz p m c)) :
    p = c * factor μ dt L t ∧ m = -(c * factor μ dt L t) := by
  have hp : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have he (f : groupTests) :
      p * form (re_sq hz) hp f + m * form (re_sq hz) hm f =
        c * (factor μ dt L t * (form (re_sq hz) hp f - form (re_sq hz) hm f)) := by
    rw [← show (testTransfer μ dt L t f).val z₀ = factor μ dt L t *
        (form (re_sq hz) hp f - form (re_sq hz) hm f) from testTransfer_central μ dt L t f hz]
    exact h.eq (rows_transfer μ dt L t hS f)
  obtain ⟨f,hf,hf'⟩ := exists_isolating (re_sq hz) hp
  obtain ⟨g,hg,hg'⟩ := exists_isolating (re_sq hz) hm
  constructor
  · simpa [hf, hf' (re_sq hz) hm (.inr (by norm_num))] using he f
  · simpa [hg, hg' (re_sq hz) hp (.inr (by norm_num))] using he g

include hS in
theorem interpolates (ha : z₀ ∈ closure S) :
    Interpolates (rows μ dt L t S)
      (endpoint hz (c * factor μ dt L t) (-(c * factor μ dt L t)) c) := by
  have := mem_closure_iff_comap_neBot.mp ha
  have ht : Tendsto (fun z : S => z.val) (comap Subtype.val (𝓝 z₀)) (𝓝 z₀) := tendsto_comap
  refine Interpolates.of_tendsto (l := comap Subtype.val (𝓝 z₀)) (fun z : S =>
    Finsupp.single z c) ?_
  have hv (g : torusTests d) := (((test_continuous (coords_continuous d) g).tendsto z₀).comp
    ht).const_mul c
  rintro (f | g)
  · simp only [Finsupp.linearCombination_single, smul_eq_mul, rows_transfer μ dt L t hS f]
    have he := hv (testTransfer μ dt L t f)
    rw [testTransfer_central μ dt L t f hz, signed, LinearMap.sub_apply, mul_sub,
      mul_sub, ← mul_assoc, ← mul_assoc] at he
    simp only [endpoint, Sum.elim_inl, neg_mul, ← sub_eq_add_neg]
    exact he
  · simp only [Finsupp.linearCombination_single, smul_eq_mul]
    exact hv g

include hS in
/-- Both the coefficients and, for nonzero torus weight, accumulation at the
given endpoint are necessary and sufficient for simultaneous finite interpolation. -/
theorem interpolates_iff :
    Interpolates (rows μ dt L t S) (endpoint hz p m c) ↔
      p = c * factor μ dt L t ∧ m = -(c * factor μ dt L t) ∧ (c = 0 ∨ z₀ ∈ closure S) := by
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := forced μ dt L t hS hz p m c h
    refine ⟨hp,hm,or_iff_not_imp_right.mpr fun hn => ?_⟩
    obtain ⟨g,hg,hg'⟩ := separate hn
    have he : rows μ dt L t S (.inr g) = rows μ dt L t S (.inr 0) := by
      funext z
      exact hg' z.val z.property
    simpa [endpoint, hg] using h.eq he
  · rintro ⟨rfl,rfl,h | h⟩
    · subst c
      intro s
      refine ⟨0, fun x _ => ?_⟩
      cases x <;> simp [endpoint]
    · exact interpolates μ dt L t hS hz c h

theorem one_side_iff {ε : ℝ} (he : ε ^ 2 = 1) :
    Interpolates (rows μ dt L t {z : Torus d | 0 < ε * z.val.val.im}) (endpoint hz p m 1) ↔
      p = factor μ dt L t ∧ m = -factor μ dt L t := by
  have h := mem_closure_iff_nhdsWithin_neBot.mpr (side_neBot he hz)
  rw [interpolates_iff μ dt L t (S := {z : Torus d | 0 < ε * z.val.val.im})
    (fun z (h' : 0 < ε * z.val.val.im) =>
    right_ne_zero_of_mul h'.ne')]
  simp [h]

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
