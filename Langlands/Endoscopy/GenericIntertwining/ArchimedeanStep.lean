import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHeredity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat

/-! # Lifting an inner coefficient using two Jacquet continuations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {Q S : ParabolicPair P.zeroLevi} {U : Subgroup G}

/-- A Jacquet continuation through the given pair of exponents. Its auxiliary
path and the overlap of convergence regions belong to this parabolic alone. -/
structure HeredityData (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup) (ν : Q.ComplexDual) (η : P.ComplexDual)
    (Λ : Module.Dual ℂ (Q.normalizedInductionSmooth σ ν))
    (Ω : WeylLift.refinedSource σ ν η → ℂ) where
  V : Subgroup P.zeroLeviSubgroup
  ψ : V →* ℂˣ
  a : JacquetCell V
  d : JacquetCell U
  finite : SFinite a.μ
  product : CellProduct a c d ψ χ
  measure : MeasurePreserving product.chart (a.μ.prod c.μ) d.μ
  ω : Module.Dual ℂ σ.Space
  v : ℂ → Q.ComplexDual
  e : ℂ → P.ComplexDual
  L : ∀ z, Whittaker.functionals V ψ (Ind Q σ (v z))
  H : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q (v z) (e z)))
  D : Set ℂ
  D' : Set ℂ
  A : Set ℂ
  A' : Set ℂ
  B : Set ℂ
  inner : Continues a ψ σ v ω L D A
  full : Continues d χ (P.refinementCoefficient Q σ)
    (fun z => P.parabolicRefinementParameter Q (v z) (e z)) ω H D' A'
  isOpen : IsOpen B
  connected : IsPreconnected B
  subset : B ⊆ D ∩ D'
  overlap : (B ∩ (A ∩ A')).Nonempty
  bounds : ∀ f : ∀ z, WeylLift.refinedSource σ (v z) (e z),
    Flat (P.refinementCoefficient Q σ) (fun z => P.parabolicRefinementParameter Q (v z) (e z)) f →
      OuterBounds c χ L f B
  s : ℂ
  mem : s ∈ B
  hv : v s = ν
  he : e s = η
  innerValue : ∀ f, (L s).val ⟨f.val, by rw [hv]; exact f.property⟩ = Λ f
  fullValue : ∀ F, (H s).val ⟨F.val, by rw [hv, he]; exact F.property⟩ = Ω F

variable {c : JacquetCell U} [SFinite c.μ] {χ : U →* ℂˣ}
    {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ν : Q.ComplexDual} {η : P.ComplexDual}
    {Λ : Module.Dual ℂ (Q.normalizedInductionSmooth σ ν)}

theorem HeredityData.outer {Ω : WeylLift.refinedSource σ ν η → ℂ}
    (h : HeredityData c χ σ ν η Λ Ω) :
    OuterJacquet c χ (fun g => ParabolicPair.levelSection σ ν η g) Λ Ω := by
  obtain ⟨V, ψ, a, d, hfin, p, hm, ω, v, e, L, H, D, D', A, A', B, ha, hd, ho, hc,
    hb, h₀, hbound, s, hs, rfl, rfl, hL, hH⟩ := h
  have houter := p.heredity hm ha hd ho hc hb h₀ (hasFlatLifts _) hbound hs
  intro F
  simpa only [hL, hH] using houter F

namespace WeylLift

variable {w : WeylLift Q S} [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
    {μ : Measure w.domain} {ξ : Measure w.ambient.domain}
    {J : w.Operator σ ν} {T : w.ambient.Operator (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η)}
    {Ω : Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η))}
    {Ω' : Whittaker.functionals U χ (Ind (P.refinement S) (w.ambient.act (P.refinementCoefficient Q σ))
      (w.ambient.parameter (P.parabolicRefinementParameter Q ν η)))}
    {Λ' : Module.Dual ℂ (S.normalizedInductionSmooth (w.act σ) (w.parameter ν))}

/-- Use separate continuation paths for the source and target. Only the outer
cell and its character and measure have to match in the two outer integrals. -/
theorem reduction_of_heredity (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hJ : w.Realizes μ J) (hT : w.ambient.Realizes ξ T)
    (h : HeredityData c χ σ ν η Λ Ω.val)
    (h' : HeredityData c χ (w.act σ) (w.parameter ν) η Λ'
      (fun F => Ω'.val ⟨F.val, by rw [w.ambient_parameter ν η]; exact F.property⟩))
    {ι : Type*} {C : ι → ℂ} (i : ι) (hC : ∀ f, C i * Λ' (J f) = Λ f) :
    Reduction χ C w.ambient (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η) T Ω Ω' [i] := by
  refine reduction_of_level hm hJ hT h.outer ?_ i hC
  intro F
  exact h'.outer ⟨F.val, by rw [← w.ambient_parameter ν η]; exact F.property⟩

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
