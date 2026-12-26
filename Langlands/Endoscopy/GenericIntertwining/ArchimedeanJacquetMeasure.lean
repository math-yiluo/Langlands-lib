import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalComparison

/-! # Invariance of the comparison under a common change of Jacquet measure -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P T : ParabolicPair R} [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x ν : P.ComplexDual}
  {ω : Module.Dual ℂ σ.Space} {c d : JacquetCell U}

/-- Change only the Haar measure of a Jacquet cell. -/
def withJacquetMeasure (c : JacquetCell U) (μ : Measure c.domain) (h : μ.IsHaarMeasure) : JacquetCell U :=
  { c with μ := μ, haar := h }

omit [IsTopologicalGroup G] in
theorem exists_withJacquetMeasure (ho : d.opp = c.opp) (hl : d.long = c.long) :
    ∃ (μ : Measure c.domain) (h : μ.IsHaarMeasure), d = withJacquetMeasure c μ h := by
  have hd : d.domain = c.domain := by
    ext g
    rw [d.mem_domain, c.mem_domain, ho, hl]
  cases c
  cases d
  cases ho
  cases hl
  cases hd
  exact ⟨_, _, rfl⟩

theorem EntireJacquet.with_measure {Ω} (h : EntireJacquet c χ σ ω Ω)
    (μ : Measure c.domain) (hμ : μ.IsHaarMeasure) {k : NNReal} (hk : μ = k • c.μ) :
    EntireJacquet (withJacquetMeasure c μ hμ) χ σ ω (fun z => ((k : ℝ) : ℂ) • Ω z) where
  chamber := by
    obtain ⟨t, ht⟩ := h.chamber
    refine ⟨t, fun z hz F => ?_⟩
    obtain ⟨hi, he⟩ := ht z hz F
    change Integrable (integrand c χ ω F) μ ∧
      (∫ n, integrand c χ ω F n ∂μ) = ((k : ℝ) : ℂ) * (Ω z).val F
    rw [hk, integral_smul_nnreal_measure, he]
    exact ⟨hi.smul_measure_nnreal, Complex.real_smul⟩
  analytic p hp f hf := analyticOnNhd_const.mul (h.analytic p hp f hf)

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P T} {N : w.MeromorphicFamily σ x} {r : ℂ}

theorem JacquetComparison.with_measure (h : N.JacquetComparison ν r c c χ ω)
    (μ : Measure c.domain) (hμ : μ.IsHaarMeasure) {k : NNReal} (hk : μ = k • c.μ) (hk' : 0 < k) :
    N.JacquetComparison ν r (withJacquetMeasure c μ hμ) (withJacquetMeasure c μ hμ) χ ω := by
  have hn : ((k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hk'.ne')
  obtain ⟨Ω, Ω', ⟨he, hz⟩, ⟨he', hz'⟩, e⟩ := h
  refine ⟨_, _, ⟨he.with_measure μ hμ hk, fun z => smul_ne_zero hn (hz z)⟩,
    ⟨he'.with_measure μ hμ hk, fun z => smul_ne_zero hn (hz' z)⟩, e.regular, ?_⟩
  exact congrArg (fun L => ((k : ℝ) : ℂ) • L) e.equation

/-- Comparisons using the same cell on both sides are independent of the
normalization of its Haar measure. -/
theorem JacquetComparison.change_cell [BorelSpace G] (h : N.JacquetComparison ν r c c χ ω)
    (hop : c.opp = P.coverNbar (MonoidHom.id G)) (ho : d.opp = c.opp) (hl : d.long = c.long) :
    N.JacquetComparison ν r d d χ ω := by
  obtain ⟨μ, hμ, rfl⟩ := exists_withJacquetMeasure ho hl
  have := R.locallyCompactSpace
  have := R.secondCountableTopology
  have hd : IsClosed (c.domain : Set G) := by
    have he : (c.domain : Set G) = (fun n => c.long⁻¹ * n * c.long) ⁻¹'
        (P.oppositePair.nilradicalSubgroup : Set G) := by
      ext n
      exact (c.mem_domain n).trans (by rw [hop, P.coverNbar_id]; rfl)
    rw [he]
    exact P.oppositePair.isClosed_nilradicalSubgroup.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have : LocallyCompactSpace c.domain := hd.locallyCompactSpace
  have : SecondCountableTopology c.domain :=
    inferInstanceAs (SecondCountableTopology ↥(c.domain : Set G))
  have := c.haar
  exact h.with_measure μ hμ (Measure.isMulLeftInvariant_eq_smul μ c.μ)
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μ c.μ)

end WeylLift.MeromorphicFamily

namespace MinimalCells

variable [BorelSpace G] {Q : ParabolicPair P.zeroLevi} {V : Subgroup P.zeroLeviSubgroup}
  {ψ : V →* ℂˣ} {a : JacquetCell V} {j : JacquetCell U} (s : MinimalCells Q a j d ψ χ)
  {ρ : HilbertRepresentation.{v,b} (P.refinement Q).zeroLeviSubgroup}
  {w : WeylLift (P.refinement Q) (P.refinement Q)} {y t : (P.refinement Q).ComplexDual}
  {N : w.MeromorphicFamily ρ y} {r : ℂ} {ℓ : Module.Dual ℂ ρ.Space}

/-- Return from product normalization to the original full cell. -/
theorem original_comparison (h : N.JacquetComparison t r s.fullCell s.fullCell χ ℓ) :
    N.JacquetComparison t r d d χ ℓ :=
  h.change_cell s.full_generic.choose_spec.opposite rfl rfl

end MinimalCells
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
