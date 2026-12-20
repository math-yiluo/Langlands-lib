import Langlands.Endoscopy.Generic.ExternalTrace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Character
open scoped TensorProduct
universe g h v w

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (hρ : IsAdmissible ρ) (hσ : IsAdmissible σ)
    (h : IsAdmissible (MixedProductTensor.external ρ σ))

private theorem tensorTrace (A : finiteRankEnd V) (B : finiteRankEnd W)
    (T : finiteRankEnd (V ⊗[ℂ] W)) (ht : T.val = TensorProduct.map A.val B.val) :
    FiniteRankEnd.trace T = FiniteRankEnd.trace A * FiniteRankEnd.trace B := by
  rw [FiniteRankEnd.trace_eq_of_factorization T
    (TensorProduct.map A.val.rangeRestrict B.val.rangeRestrict)
    (TensorProduct.map A.val.range.subtype B.val.range.subtype) (by
      rw [← TensorProduct.map_comp, ht]; rfl),
    ← TensorProduct.map_comp, LinearMap.trace_tensorProduct']
  rfl

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [T2Space H] [TotallyDisconnectedSpace H] in
private theorem tensorAction (f : SchwartzBruhat G) (b : SchwartzBruhat H) :
    Hecke.integratedAction (μ.prod ν) (MixedProductTensor.external ρ σ) h.1 (f.tensor b) =
      TensorProduct.map (Hecke.integratedAction μ ρ hρ.1 f)
        (Hecke.integratedAction ν σ hσ.1 b) := by
  classical
  ext x y
  change Hecke.integratedAction (μ.prod ν) (MixedProductTensor.external ρ σ) h.1
    (f.tensor b) (x ⊗ₜ[ℂ] y) = (Hecke.integratedAction μ ρ hρ.1 f x) ⊗ₜ[ℂ]
      (Hecke.integratedAction ν σ hσ.1 b y)
  let s := Hecke.actionIntegrand ρ hρ.1 f x
  let t := Hecke.actionIntegrand σ hσ.1 b y
  let rect (a : V × W) := (s ⁻¹' {a.1}) ×ˢ (t ⁻¹' {a.2})
  rw [Hecke.integratedAction_eq_sum_of_presentation _ _ _ _ _ (s.range ×ˢ t.range)
    rect (fun a => a.1 ⊗ₜ[ℂ] a.2)
    (fun a _ => (s.measurableSet_fiber a.1).prod (t.measurableSet_fiber a.2))
    (fun a _ ha => by
      unfold rect
      rw [Measure.prod_prod]
      apply ENNReal.mul_lt_top
      · apply (Hecke.actionIntegrand_finMeasSupp μ ρ hρ.1 f x).meas_preimage_singleton_ne_zero
        intro he
        exact ha (by rw [he, TensorProduct.zero_tmul])
      · apply (Hecke.actionIntegrand_finMeasSupp ν σ hσ.1 b y).meas_preimage_singleton_ne_zero
        intro he
        exact ha (by rw [he, TensorProduct.tmul_zero]))
    (fun z => by
      rw [Finset.sum_eq_single (s z.1, t z.2)]
      · rw [Set.indicator_of_mem (show z ∈ rect (s z.1, t z.2) from ⟨rfl,rfl⟩)]
        rcases z with ⟨g,h⟩
        simp [s,t, MixedProductTensor.external_tmul, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, mul_smul]
        rw [smul_comm]
      · intro a _ ha
        apply Set.indicator_of_notMem
        intro he
        exact ha (Prod.ext (Set.mem_singleton_iff.mp he.1).symm
          (Set.mem_singleton_iff.mp he.2).symm)
      · exact fun hn => False.elim (hn (Finset.mem_product.mpr
          ⟨s.mem_range_self _, t.mem_range_self _⟩)))]
  change _ = (∑ a ∈ s.range, ((μ (s ⁻¹' {a})).toReal : ℂ) • a) ⊗ₜ[ℂ]
    (∑ b ∈ t.range, ((ν (t ⁻¹' {b})).toReal : ℂ) • b)
  rw [Finset.sum_product, TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro a _
  rw [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [rect, Measure.prod_prod, ENNReal.toReal_mul, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, mul_smul]
  rw [smul_comm]

theorem externalTrace : ExternalTraceStatement.{g,h,v,w} := by
  intro G _ _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ _ ν _ f n u b hf V _ _ W _ _ ρ σ hρ hσ h
  have eq : f = ∑ k, (u k).tensor (b k) := by
    ext ⟨x,y⟩
    simpa [Submodule.coe_sum, Finset.sum_apply] using hf (x,y)
  rw [eq, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply tensorTrace
  exact tensorAction μ ν ρ σ hρ hσ h _ _

end Langlands.Endoscopy.Generic
