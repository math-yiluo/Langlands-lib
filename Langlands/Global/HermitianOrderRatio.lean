import Langlands.Global.HermitianAdelicOrder
import Langlands.Global.HermitianAxisRatio

/-! # Common projection ratios at sufficiently divisible order levels -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
open Langlands.Shimura Module Set MeasureTheory MeasureTheory.Measure
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (σ : AlgebraInvolution ℚ B) (a a' : rationalLevels σ)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
local notation "a₂" => ((1 : Af) ⊗ₜ[ℚ] (a:B))
local notation "a₂'" => ((1 : Af) ⊗ₜ[ℚ] (a':B))
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "c₂" => algebraMap ℚ Af (2:ℚ)⁻¹
local notation "L₁" => frameLineGroup S (realLevel σ a)
local notation "L₁'" => frameLineGroup S (realLevel σ a')
local notation "L₂" => frameLineGroup W a₂
local notation "L₂'" => frameLineGroup W a₂'

/-- The finite line isometries with weighted displacement in the scaled order. -/
def frameLineLevel (Λ : Subring B) (M : ℕ) : Set L₂ :=
  {g | a₂ * (g.val.val - 1) ∈ adelicFrameOrder Λ M}

/-- Matching on a family of levels cofinal for divisibility. -/
def MatchedFrameLineLevels (Λ : Subring B) (ρ : Measure L₂) (ρ' : Measure L₂') : Prop :=
  ∀ L : ℕ, 0 < L → ∃ M : ℕ, M ≠ 0 ∧ L ∣ M ∧
    ρ (frameLineLevel σ a Λ M) = ρ' (frameLineLevel σ a' Λ M)

variable [IsSimpleRing B] {Λ : Subring B}
    (ha : IsUnit (a : B)) (ha' : IsUnit (a' : B))
local notation "u" => finiteFrameUnit σ a ha
local notation "u'" => finiteFrameUnit σ a' ha'

include ha' in
/-- The projected mass comparison at an order level with arithmetic data. -/
theorem order_projection_ratio (hone : (a' : B) = 1)
    (hσ : σ.IsSecondKind) (hdiv : ∀ z : B, z ≠ 0 → IsUnit z)
    {I : AddSubgroup Bf} (hc : IsCompact (I : Set Bf)) (ho : IsOpen (I : Set Bf))
    (hcmp : HasAdelicFrameComparison σ u I) :
    ∃ (H : IsFrameCongruenceLevel W a₂ I) (K : IsFrameCongruenceLevel W a₂' I),
      (∀ {x y : Bf}, x ∈ I → a₂ * y ∈ I → c₂ • (x*y) ∈ I) ∧
      (∀ {x y : Bf}, x ∈ I → a₂' * y ∈ I → c₂ • (x*y) ∈ I) ∧
      ∃ x : ℝ, 0 < x ∧ HasFrameProjectionRatio σ a H x ∧ HasFrameProjectionRatio σ a' K x := by
  have he : u' = 1 := by
    apply Units.ext
    change a₂' = 1
    rw [hone]
    rfl
  obtain ⟨N,e,w,J,h,h',ht,hf,hf'⟩ := hcmp
  rw [← he] at h' ht hf'
  exact ⟨h.level,h'.level,h.half_mul,h'.half_mul,
    exists_commonFrameProjectionRatio σ a ha h.level a' ha' h'.level hσ hdiv ht hf hf' hc ho⟩

variable {σ a a' ha ha'} {ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)))}
    {ρ' : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a':B)))}
    [ρ.IsHaarMeasure] [ρ'.IsHaarMeasure] {τ τ' : AlgebraInvolution ℚ B} {m : ℕ}
local notation "h₁" => ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "h₂" => ha'.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)

/-- For a division algebra the comparison of adelic line domains reduces to
matching masses of weighted finite levels. -/
theorem MatchedFrameLineLevels.line_mass_eq (hm : MatchedFrameLineLevels σ a a' Λ ρ ρ')
    (hone : (a' : B) = 1) (hσ : σ.IsSecondKind) (hΛ : σ.IsStableOrder Λ)
    (hdiv : ∀ z : B, z ≠ 0 → IsUnit z) (tw : IsFrameLineTwist σ a τ)
    (tw' : IsFrameLineTwist σ a' τ') (β : Basis (Fin m) ℝ σ.realSkew) :
    ∃ (μ : Measure L₁) (μ' : Measure L₁'), μ.IsHaarMeasure ∧ μ'.IsHaarMeasure ∧
      (tw.lie h₁).HasExponentialDensity μ τ.realSkewTraceForm
        (Real.sqrt |(τ.realSkewTraceForm.toMatrix (tw.lineBasis h₁ β)).det|)⁻¹ ∧
      (tw'.lie h₂).HasExponentialDensity μ' τ'.realSkewTraceForm
        (Real.sqrt |(τ'.realSkewTraceForm.toMatrix (tw'.lineBasis h₂ β)).det|)⁻¹ ∧
      (μ.prod ρ) (frameLineDomain σ a) = (μ'.prod ρ') (frameLineDomain σ a') := by
  have hs : σ a = a := sub_eq_zero.mp a.property
  obtain ⟨L,hL,hcmp⟩ := exists_adelicFrameComparison hσ hΛ ha.unit hs u rfl
  obtain ⟨M,hM,hd,he⟩ := hm L hL
  obtain ⟨hc,ho⟩ := adelicFrameOrder_compact_open hΛ hM
  obtain ⟨H,K,hhalf,hhalf',x,hx,hp,hp'⟩ :=
    order_projection_ratio σ a a' ha ha' hone hσ hdiv hc ho (hcmp M hM hd)
  exact hp.line_mass_eq (ha := ha) (ha' := ha') (ρ := ρ) (ρ' := ρ') hp' hx.ne'
    hc ho hhalf hhalf' he hσ hdiv tw tw' β

end Langlands.Global.WeilSiegel
