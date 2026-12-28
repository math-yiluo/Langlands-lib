import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralData

/-! # Matching smooth and meromorphic Weyl integrals -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set Langlands.Analysis.Meromorphic Module
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R}

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

namespace WeylLift.IntegralData

variable {w : WeylLift S T} {I : w.IntegralData} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {x : S.ComplexDual} {N : w.MeromorphicFamily σ x} {μ η : Measure w.domain}
  {c : S.ComplexDual → ℂ} {d : ℝ≥0}

/-- Normalization by the prescribed data at the level of regular meromorphic
families, with no smoothness requirement on the continuation. -/
def RegularNormalization (I : w.IntegralData) (N : w.MeromorphicFamily σ x) : Prop :=
  N.ByIntegral I.measure I.scalar

theorem RegularNormalization.regular (h : I.RegularNormalization N) :
    N.RegularOnImaginary :=
  MeromorphicFamily.ByIntegral.regular h

theorem byIntegral (h : I.Normalizes N) : I.RegularNormalization N := by
  obtain ⟨_, J, hn⟩ := h
  exact ⟨_, I.mero, J.family x, J.family_fromIntegral x, hn⟩

/-- The matching condition transports the same regular extension, even when only
meromorphic agreement with the continued integral is available. -/
theorem Matches.byIntegral (hm : I.Matches μ c) (h : N.ByIntegral μ c) :
    I.RegularNormalization N := by
  unfold RegularNormalization
  obtain ⟨r, hr, hμ, W, ho, hn, he⟩ := hm
  obtain ⟨_, hc, J, hj, hN⟩ := h
  let q : ℝ≥0 := ⟨r, hr.le⟩
  have hq : 0 < q := hr
  have hqμ : I.measure = q • μ := by
    rw [hμ, show r = (q : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hqμ]
  refine ⟨_, I.mero, _, hj.smul hq, hN.regular, hN.agrees.trans ?_⟩
  apply (J.scale hc).mero.eqOn_of_open
    ((J.scale (isMeromorphicOn_const ((q : ℝ) : ℂ))).scale I.mero).mero ho hn
  rintro t ⟨ht, -, -⟩ F _
  simp only [MeromorphicFamily.scale, inPicture_smul, smul_smul, show (q : ℝ) = r from rfl,
    mul_comm (I.scalar t) (r : ℂ), he t ht]

/-- Move a positive constant from the reference measure to its multiplier. -/
theorem matches_smul_iff (hd : 0 < d) (hμ : μ = d • η) :
    I.Matches μ c ↔ I.Matches η (fun z => ((d : ℝ) : ℂ) * c z) := by
  have hd' : 0 < (d : ℝ) := hd
  have he : μ = ENNReal.ofReal (d : ℝ) • η := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hμ
  constructor
  · rintro ⟨r, hr, h, W, ho, hn, hW⟩
    refine ⟨(d : ℝ) * r, mul_pos hd' hr, ?_, W, ho, hn, fun z hz => ?_⟩
    · rw [h, he, smul_smul, ENNReal.ofReal_mul hd'.le, mul_comm]
    · rw [Complex.ofReal_mul, mul_assoc, hW z hz]
  · rintro ⟨r, hr, h, W, ho, hn, hW⟩
    refine ⟨(d : ℝ)⁻¹ * r, mul_pos (inv_pos.mpr hd') hr, ?_, W, ho, hn, fun z hz => ?_⟩
    · rw [h, he, smul_smul, ← ENNReal.ofReal_mul (mul_pos (inv_pos.mpr hd') hr).le,
        mul_comm _ (d : ℝ), mul_inv_cancel_left₀ hd'.ne']
    · rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, hW z hz,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd'.ne')]

end WeylLift.IntegralData

namespace RootSpectrum.SplitWalls

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0}
  {B : RootBases S} {r : ℝ≥0} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} {j : CompactLabel S} {I : j.lift.IntegralData} {c : S.ComplexDual → ℂ}
  (h : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0)

include h hr

theorem matches_coordinates {ι : Type*} [Fintype ι] (A : Basis ι ℝ j.lift.reverseSpace) :
    I.Matches (D.splitMeasure j) c ↔ I.Matches (j.lift.coordinateQuotient A r)
      (fun z => ((B.splitCoordinateScale q j A : ℝ) : ℂ) * c z) :=
  IntegralData.matches_smul_iff (h.splitCoordinateScale_pos A hr) (h.splitMeasure_coordinates A hr)

theorem matches_roots :
    I.Matches (D.splitMeasure j) c ↔ I.Matches (B.rootVolume r j.lift j.lift)
      (fun z => (((∏ α ∈ (labeling S).crossings (baseLabel S) j, q α) : ℝ≥0) : ℝ) * c z) := by
  have he := h.splitMeasure_eq hr j
  rw [B.labelMeasure_eq_rootVolume] at he
  apply IntegralData.matches_smul_iff _ he
  apply pos_iff_ne_zero.mpr
  intro hz
  exact (D.splitMeasure_spec j).2.1 (he.trans (by rw [hz, zero_smul]))

end RootSpectrum.SplitWalls
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
