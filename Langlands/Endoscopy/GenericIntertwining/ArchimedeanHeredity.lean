import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquet
import Langlands.Analysis.DominatedHolomorphicIntegral

/-! # Continuation of the iterated Jacquet integral in the outer chamber -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory Filter Metric
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

theorem flat_through {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    (h : ∀ p, HasFlatLifts σ p) {p : ℂ → P.ComplexDual} (s : ℂ)
    (F : P.normalizedInductionSmooth σ (p s)) :
    ∃ f : ∀ z, P.normalizedInductionSmooth σ (p z), Flat σ p f ∧ f s = F := by
  classical
  let e : Equiv.Perm ℂ := Equiv.swap 0 s
  have he : e 0 = s := Equiv.swap_apply_left _ _
  have hs : e.symm s = 0 := by rw [← he, e.symm_apply_apply]
  obtain ⟨g, hg, hg₀⟩ := h (p ∘ e) (show P.normalizedInductionSmooth σ (p (e 0)) from
    ⟨F.val, by rw [he]; exact F.property⟩)
  let f : ∀ z, P.normalizedInductionSmooth σ (p z) := fun z =>
    ⟨(g (e.symm z)).val, by simpa only [Function.comp_apply, e.apply_symm_apply] using
      (g (e.symm z)).property⟩
  refine ⟨f, fun z k hk => (hg (e.symm z) k hk).trans (hg (e.symm 0) k hk).symm, ?_⟩
  apply Subtype.ext
  change (g (e.symm s)).val = F.val
  rw [hs, hg₀]

variable [MeasurableSpace G] {Q : ParabolicPair P.zeroLevi}
    {U : Subgroup G} {V : Subgroup P.zeroLeviSubgroup}
    {a : JacquetCell V} {c d : JacquetCell U} {ψ : V →* ℂˣ} {χ : U →* ℂˣ}
    {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
    {v : ℂ → Q.ComplexDual} {e : ℂ → P.ComplexDual}
    {L : ∀ z, Whittaker.functionals V ψ (Ind Q σ (v z))}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q (v z) (e z)))}

def outerKernel (c : JacquetCell U) (χ : U →* ℂˣ)
    (L : ∀ z, Whittaker.functionals V ψ (Ind Q σ (v z)))
    (f : ∀ z, WeylLift.refinedSource σ (v z) (e z)) (z : ℂ) (n : c.domain) : ℂ :=
  (L z).val (ParabolicPair.levelSection σ (v z) (e z) (n.val⁻¹ * c.long) (f z)) *
    (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹

/-- Estimates only for the outer integrand, with the continued inner functional. -/
structure OuterBounds (c : JacquetCell U) (χ : U →* ℂˣ)
    (L : ∀ z, Whittaker.functionals V ψ (Ind Q σ (v z)))
    (f : ∀ z, WeylLift.refinedSource σ (v z) (e z)) (B : Set ℂ) : Prop where
  meas : ∀ z, AEStronglyMeasurable (outerKernel c χ L f z) c.μ
  diff : ∀ᵐ n ∂c.μ, DifferentiableOn ℂ (fun z => outerKernel c χ L f z n) B
  majorant : ∀ z ∈ B, ∃ r : ℝ, 0 < r ∧ ball z (2 * r) ⊆ B ∧
    ∃ g : c.domain → ℝ, Integrable g c.μ ∧
      ∀ᵐ n ∂c.μ, ∀ t ∈ ball z (2 * r), ‖outerKernel c χ L f t n‖ ≤ g n

variable {ω : Module.Dual ℂ σ.Space} {D D' A A' B : Set ℂ}

/-- Continue only the inner functional while retaining the outer integral.
An open overlap with the original two integral formulas suffices. -/
theorem CellProduct.heredity [SFinite a.μ] [SFinite c.μ] (p : CellProduct a c d ψ χ)
    (hm : MeasurePreserving p.chart (a.μ.prod c.μ) d.μ)
    (ha : Continues a ψ σ v ω L D A)
    (hd : Continues d χ (P.refinementCoefficient Q σ)
      (fun z => P.parabolicRefinementParameter Q (v z) (e z)) ω Ω D' A')
    (hB : IsOpen B) (hc : IsPreconnected B) (hb : B ⊆ D ∩ D') (h₀ : (B ∩ (A ∩ A')).Nonempty)
    (hl : ∀ q, HasFlatLifts (P.refinementCoefficient Q σ) q)
    (h : ∀ f : ∀ z, WeylLift.refinedSource σ (v z) (e z),
      Flat (P.refinementCoefficient Q σ) (fun z => P.parabolicRefinementParameter Q (v z) (e z)) f →
        OuterBounds c χ L f B)
    {s : ℂ} (hs : s ∈ B) :
    OuterJacquet c χ (fun g => ParabolicPair.levelSection σ (v s) (e s) g) (L s).val (Ω s).val := by
  intro F
  obtain ⟨f, hf, rfl⟩ := flat_through hl
    (p := fun z => P.parabolicRefinementParameter Q (v z) (e z)) s F
  obtain ⟨hi, hdiff⟩ := Langlands.Analysis.dominatedHolomorphicIntegral c.μ B
    (outerKernel c χ L f) (h f hf).meas (h f hf).diff (h f hf).majorant
  refine ⟨hi s hs, ?_⟩
  obtain ⟨z, hz, hz'⟩ := h₀
  apply (hdiff.analyticOnNhd hB).eqOn_of_preconnected_of_eventuallyEq
    ((hd.analytic f hf).mono (fun t ht => (hb ht).2)) hc hz _ hs
  filter_upwards [(ha.openRegion.inter hd.openRegion).mem_nhds hz'] with t ht
  exact (p.outer_of_continues hm ha hd ht (f t)).2

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
