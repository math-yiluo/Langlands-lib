import Langlands.Global.HermitianFrameTraceLevel
import Langlands.Global.HermitianFrameSuborder
import Langlands.Global.HermitianSplitLevel

/-! # Matching finite line levels using congruences of similitudes -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module MeasureTheory
open scoped TensorProduct ENNReal Classical

namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {Λ : Subring B} {m : ℕ} {a a' : rationalLevels σ}
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
local notation "W" => σ.baseChange Af
local notation "T" => τ.baseChange Af
local notation "L" => frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a:B))
local notation "L'" => frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a':B))

/-- The mass of the multiplier image times the line mass is the finite
similitude mass weighted by the real determinant. Only congruences at
stable orders are tested. -/
def HasFrameLineNormalization (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (β : Basis (Fin m) ℝ σ.realSkew) (μ : Measure τ.FiniteAdelicPoints) (ρ : Measure (frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a:B))))
    (v : Set Afˣ → ℝ≥0∞) : Prop :=
  ∀ Γ : Subring B, τ.IsStableOrder Γ → ∀ N : ℕ, N ≠ 0 →
    v (frameMultiplierLevel τ Γ N) ≠ 0 ∧ v (frameMultiplierLevel τ Γ N) ≠ ∞ ∧
    ρ (ht.finiteInclusion ⁻¹' (τ.congruencePoints Γ N : Set (T).similitudes)) *
      v (frameMultiplierLevel τ Γ N) = μ (τ.congruencePoints Γ N) * ENNReal.ofReal (frameLineWeight a ht β)

variable [IsSimpleRing B] {μ : Measure τ.FiniteAdelicPoints} {μ' : Measure σ.FiniteAdelicPoints}
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure]

/-- A common scaling of the two lattices makes the split orders work for
all sufficiently divisible congruence levels. -/
theorem exists_frameMatchedOrders (hσ : σ.IsSecondKind) (hΛ : σ.IsStableOrder Λ)
    (ht : IsFrameAdjoint σ (a:B) τ) (ht' : IsFrameAdjoint σ (a':B) σ)
    (b : Basis (Fin m) ℤ (frameSkewLattice σ Λ))
    (hc : AreFiniteCongruenceTraceCompatible σ τ μ' μ Λ) :
    ∃ (Γ Γ' : Subring B) (M P : ℕ), τ.IsStableOrder Γ ∧ σ.IsStableOrder Γ' ∧ 0 < M ∧ 0 < P ∧
    ∀ N : ℕ, 0 < N → P ∣ N →
      ht.finiteInclusion ⁻¹' (τ.congruencePoints Γ N : Set (T).similitudes) = frameLineLevel σ a Λ (N*M) ∧
      ht'.finiteInclusion ⁻¹' (σ.congruencePoints Γ' N : Set (W).similitudes) = frameLineLevel σ a' Λ (N*M) ∧
      frameMultiplierLevel τ Γ N = frameMultiplierLevel σ Γ' N ∧
      μ (τ.congruencePoints Γ N) * ENNReal.ofReal (frameLineWeight a ht (frameRealSkewBasis hΛ b)) =
      μ' (σ.congruencePoints Γ' N) * ENNReal.ofReal (frameLineWeight a' ht' (frameRealSkewBasis hΛ b)) := by
  obtain ⟨d,hd,hi⟩ := exists_nsmul_mem_order hΛ.span (↑ht.unit.unit⁻¹ : B)
  obtain ⟨d',hd',hi'⟩ := exists_nsmul_mem_order hΛ.span (↑ht'.unit.unit⁻¹ : B)
  let M := 2*(d*d')
  have hm : 0 < M := by unfold M; positivity
  have hg : (d*d') • (↑ht.unit.unit⁻¹ : B) ∈ Λ := by
    rw [Nat.mul_comm,mul_smul]
    exact Λ.toAddSubgroup.nsmul_mem hi d'
  have hg' : (d*d') • (↑ht'.unit.unit⁻¹ : B) ∈ Λ := by
    rw [mul_smul]
    exact Λ.toAddSubgroup.nsmul_mem hi' d
  have hiM : M • (↑ht.unit.unit⁻¹ : B) ∈ Λ := by
    rw [show M = 2*(d*d') by rfl,mul_smul]
    exact Λ.toAddSubgroup.nsmul_mem hg 2
  have hiM' : M • (↑ht'.unit.unit⁻¹ : B) ∈ Λ := by
    rw [show M = 2*(d*d') by rfl,mul_smul]
    exact Λ.toAddSubgroup.nsmul_mem hg' 2
  let h := even_weightedFrameLattice (a := ht.unit.unit) ht (sub_eq_zero.mp a.property)
    (fun {_} => hΛ.stable _) hg
  let h' := even_weightedFrameLattice (a := ht'.unit.unit) ht' (sub_eq_zero.mp a'.property)
    (fun {_} => hΛ.stable _) hg'
  have hΓ := IsEvenFrameLattice.suborder (a := ht.unit.unit) h hΛ hm hiM
  have hΓ' := IsEvenFrameLattice.suborder (a := ht'.unit.unit) h' hΛ hm hiM'
  obtain ⟨p,hp,hp'⟩ := hΓ.multiplier_eq (a := ht.unit.unit) hΓ' hΛ hσ ht (sub_eq_zero.mp a.property)
  obtain ⟨q,hq,hq'⟩ := frameLineWeight_mul_eq (a := a') (a' := a) hΛ h' h ht' ht hm
    hΓ'.stable hΓ.stable b hc
  obtain ⟨k,hk,ha⟩ := exists_nsmul_mem_order hΛ.span (a:B)
  obtain ⟨k',hk',ha'⟩ := exists_nsmul_mem_order hΛ.span (a':B)
  refine ⟨h.order,h'.order,M,((2*M)*k)*((2*M)*k')*(p*q),hΓ.stable,hΓ'.stable,hm,by positivity,?_⟩
  intro N hn hN
  have h₁ := (dvd_mul_right _ (p*q)).trans hN
  have h₂ := (dvd_mul_left (p*q) _).trans hN
  exact ⟨IsEvenFrameLattice.preimage_congruencePoints (b := a) ht.unit h hΛ hm hiM ha hn.ne'
      ((dvd_mul_right _ _).trans h₁) ht,
    IsEvenFrameLattice.preimage_congruencePoints (b := a') ht'.unit h' hΛ hm hiM' ha' hn.ne'
      ((dvd_mul_left _ _).trans h₁) ht',
    hp' N hn.ne' ((dvd_mul_right p q).trans h₂), (hq' N hn ((dvd_mul_left q p).trans h₂)).symm⟩

/-- A common multiplier normalization gives equality of the line level masses
on a family cofinal for divisibility. -/
theorem HasFrameLineNormalization.matched (hσ : σ.IsSecondKind) (hΛ : σ.IsStableOrder Λ)
    {ht : IsFrameAdjoint σ (a:B) τ} {ht' : IsFrameAdjoint σ (a':B) σ}
    {b : Basis (Fin m) ℤ (frameSkewLattice σ Λ)} {ρ : Measure L} {ρ' : Measure L'}
    {v : Set Afˣ → ℝ≥0∞} (hc : AreFiniteCongruenceTraceCompatible σ τ μ' μ Λ)
    (h : HasFrameLineNormalization a ht (frameRealSkewBasis hΛ b) μ ρ v)
    (h' : HasFrameLineNormalization a' ht' (frameRealSkewBasis hΛ b) μ' ρ' v) :
    MatchedFrameLineLevels σ a a' Λ ρ ρ' := by
  obtain ⟨Γ,Γ',M,P,hΓ,hΓ',hm,hp,hcmp⟩ := exists_frameMatchedOrders hσ hΛ ht ht' b hc
  intro l hl
  let N := P*l
  have hn : 0 < N := mul_pos hp hl
  obtain ⟨hu,hu',he,hv⟩ := hcmp N hn (dvd_mul_right P l)
  obtain ⟨h₀,hfin,heq⟩ := h Γ hΓ N hn.ne'
  have heq' := (h' Γ' hΓ' N hn.ne').2.2
  rw [hu,hv] at heq
  rw [hu',← he] at heq'
  exact ⟨N*M,(mul_pos hn hm).ne',(dvd_mul_left l P).trans (dvd_mul_right N M),
    (ENNReal.mul_left_inj h₀ hfin).mp (heq.trans heq'.symm)⟩

end Langlands.Global.WeilSiegel
