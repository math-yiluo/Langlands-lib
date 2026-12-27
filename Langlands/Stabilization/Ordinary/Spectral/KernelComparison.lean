import Langlands.Stabilization.Ordinary.Spectral.LevelCorners
import Langlands.Stabilization.Ordinary.Spectral.CompressedComparison

/-! Proper inducing weights from central projections of compact convolutions. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 95000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion

open LeviInputs.Level
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

variable {ι : Type*} (K : ι → LevelKernel (E.ops.measures S.ambient))

/-- Assumptions on the compact outer kernels and on traces of the
projected products with varying middle test. -/
structure KernelCover : Prop where
  detects : ∀ π ∈ range E.label, ∃ i,
    π.val.integratedLinear (E.ops.measures S.ambient).dg (K i).kernel ≠ 0
  bounded : ∀ i, ∃ N : ℕ, ∀ᵐ π ∂E.properμ,
    Module.finrank ℂ (π.val.integratedLinear (E.ops.measures S.ambient).dg (K i).kernel).range ≤ N
  borel : ∀ i b, Measurable (E.transform ((K i).test b))
  continuous : ∀ i b M (h : M < S.ambient) (ρ : E.families.disc M),
    Continuous (E.families.inducedValue h.le (E.transform ((K i).test b)) ρ)

theorem same_transform (i : ι) (f : (K i).compression.tests) :
    ∃ b, E.transform f.val = E.transform ((K i).test b) := by
  obtain ⟨b,hb⟩ := (K i).same f
  refine ⟨b, funext fun π => ?_⟩
  simp only [transform, SpectralOperators.ordinary, CentralDatum.Level.ordinaryTrace_apply, hb π]

theorem transfer_branches (A : ContinuousInduction E.families S.ambient)
    {f g : L.Tests S.ambient} (he : E.transform f = E.transform g) :
    E.AbsoluteBranches A f = E.AbsoluteBranches A g ∧
      E.sumBranches A f = E.sumBranches A g ∧ E.induced f = E.induced g := by
  have h {M : S.Levi} (k : M ≤ S.ambient) (ρ : E.families.disc M) :
      E.branchTerm A f k ρ = E.branchTerm A g k ρ := by
    funext ξ
    rw [branchTerm, branchTerm, he]
  refine ⟨?_,?_,?_⟩
  · simp only [AbsoluteBranches, h]
  · simp only [sumBranches, h]
  · rw [E.induced_integral, E.induced_integral, he]

namespace KernelCover

variable {E K} (H : E.KernelCover K)
include H

theorem identification : E.MatrixIdentification (fun i => (K i).compression) where
  full i π _ _ := (K i).full π
  distinct i := by
    intro π hπ σ _ he
    exact (K i).distinct hπ.2 he
  cover π hπ := by
    obtain ⟨i,hi⟩ := H.detects π hπ
    exact ⟨i,(K i).dimension_pos π hi⟩
  bounded := H.bounded
  borel i f := by
    obtain ⟨b,hb⟩ := E.same_transform K i f
    rw [hb]
    exact H.borel i b
  continuous i f := by
    obtain ⟨b,hb⟩ := E.same_transform K i f
    rw [hb]
    exact H.continuous i b

variable [StandardBorelSpace (L.Rep S.ambient)]
    (A : ContinuousInduction E.families S.ambient)
    (ha : ∀ {M : S.Levi} (h : M < S.ambient), A.Regular h.le)
    (hc : ∀ M (h : M < S.ambient) (ρ : E.families.disc M),
      Continuous (E.outside.weight h.le ρ))
include ha hc

/-- Both the integrability and the comparison can be tested on the explicit products. -/
theorem tested_iff :
    (∀ i b, E.AbsoluteBranches A ((K i).test b) ∧
      E.sumBranches A ((K i).test b) = E.induced ((K i).test b)) ↔
      ∀ M (h : M < S.ambient) (ρ : E.families.disc M),
        A.weight h.le ρ = E.outside.weight h.le ρ := by
  constructor
  · intro ht
    have hs (i : ι) (f : (K i).compression.tests) :
        E.AbsoluteBranches A f.val ∧ E.sumBranches A f.val = E.induced f.val := by
      obtain ⟨b,hb⟩ := E.same_transform K i f
      obtain ⟨hi,hj,hk⟩ := E.transfer_branches A hb
      rw [hi,hj,hk]
      exact ht i b
    exact (H.identification.tested_iff A ha (fun i f => (hs i f).1) hc).mp
      (fun i f => (hs i f).2)
  · intro hw i b
    exact ⟨E.absolute_of_weights A hw _,E.sumBranches_of_weights A hw _⟩

theorem recover (ht : ∀ i b, E.AbsoluteBranches A ((K i).test b) ∧
    E.sumBranches A ((K i).test b) = E.induced ((K i).test b)) :
    (∀ f, E.AbsoluteBranches A f ∧ E.sumBranches A f = E.induced f) ∧
      A.proper = E.difference := by
  have hw := (H.tested_iff A ha hc).mp ht
  exact ⟨fun f => ⟨E.absolute_of_weights A hw f, E.sumBranches_of_weights A hw f⟩,
    E.proper_of_weights A hw⟩

end KernelCover
end Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion
