import Langlands.Representation.RealReductive.CompactCartanTraceDistributionStatement
import Langlands.Representation.RealReductive.CompactKTypeWeylNumeratorProof
import Langlands.Representation.RealReductive.CompactCartanKCasimirValue
import Langlands.Representation.RealReductive.CartanTraceCoefficients
import Langlands.Representation.RealReductive.CartanTraceSplitting
import Langlands.Representation.RealReductive.CartanTraceExchange
import Langlands.Representation.RealReductive.CompactCartanBlockTrace

/-! # The compact Weyl numerator of a regular character on an exponential slice -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory RealReductiveGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

set_option maxHeartbeats 1600000 in
theorem compactCartanTraceDistribution :
    CompactCartanTraceDistributionStatement.{u,v,w} R := by
  classical
  have hw := compactKTypeWeylNumerator.{u,v,w} R
  intro hconn 𝔱 h𝔱 P hP _ _ μ hμ π hirr hu ρ d hHC Θ hΘ θ hθ C m hm0 hmd hm _ _ dx hdx f hf hs hr a ha
  let κ : Representation ℂ R.maximalCompact π.Space :=
    π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype
  have hκ (k : R.maximalCompact) (x : π.Space) : κ k x = π.action (k : G) x := rfl
  obtain ⟨S, hB, hfd, ho, hd⟩ := exists_compactTraceBlocks hu κ hκ
  let B : S → Submodule ℂ π.Space := Subtype.val
  let σ (i : S) : Representation ℂ R.maximalCompact (B i) :=
    (⟨B i, fun g _ hx => (hB i).2.2.1 g _ hx⟩ : Subrepresentation κ).toRepresentation
  have : ∀ i, FiniteDimensional ℂ (B i) := hfd
  obtain ⟨hi, δ, hδ, hmult⟩ := compactTraceBlockDifferentials h𝔱 hP hu hirr hHC κ hκ B hB ho hd
  have : ∀ i, Nontrivial (B i) := fun i => Submodule.nontrivial_iff_ne_bot.mpr (hB i).2.1
  choose c hc hc0 hcd hca hwc using fun i => hw hconn 𝔱 h𝔱 P hP (B i) (σ i) (δ i) (hδ i) (hi i)
  have hadd : ∀ ν, HasSum (fun i => c i ν) (m ν) ∧ HasSum (fun i => ‖c i ν‖) ‖m ν‖ := by
    apply R.hasSum_compactTraceCoefficients h𝔱 hP c m hc0 hm0 hca hm
    intro ν hν
    simp only [hmd ν hν, fun i => hcd i ν hν]
    exact hmult ν
  let k (X : 𝔱) : R.maximalCompact := ⟨R.exp X, R.exp_mem_maximalCompact (h𝔱.2 X.prop)⟩
  obtain ⟨ht, htχ, b, hb, hbt, hbs, hbu⟩ := compactCartanBlockTrace h𝔱 μ π hu hΘ hθ κ hκ B hB
    ho hd k (fun _ => rfl) (S := tsupport f) hs hr
  let D := fun X : 𝔱 => ∏ᶠ α ∈ C, (1 - Complex.exp (-α X))
  have hD : Continuous D := by
    have hC : C.Finite := (R.compactPositiveRootsFinset h𝔱 hP).finite_toSet.subset
      fun _ h => (R.mem_compactPositiveRootsFinset h𝔱 hP).mpr h
    unfold D
    simp_rw [finprod_mem_eq_finite_toFinset_prod _ hC]
    exact continuous_finsetProd _ fun α _ => continuous_const.sub
      (α.continuous_of_finiteDimensional.neg.cexp)
  exact hasSum_of_compactTraceBlocks (μ := dx) f D θ hf hs hD ht
    (fun ν : 𝔱 →ₗ[ℝ] ℂ => fun X => Complex.exp (ν X))
    (fun ν => ν.continuous_of_finiteDimensional.cexp)
    (fun i X => LinearMap.trace ℂ (B i) (σ i (k X))) c hc (fun i X => hwc i X (k X) rfl)
    (fun i => (Module.finrank ℂ (B i) : ℝ)) htχ b hb hbt hbs hbu m hadd ha

end Langlands.RealReductive
