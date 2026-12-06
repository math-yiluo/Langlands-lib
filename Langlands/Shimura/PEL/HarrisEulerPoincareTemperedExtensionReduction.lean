import Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs
import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs
import Langlands.Shimura.PEL.HarrisKottwitzCohomologySums
import Langlands.Shimura.PEL.HarrisTemperedTraceDeterminationReduction

/-! # The Euler–Poincaré trace extension from a common basic expansion -/

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C

/-- Two families have equivalent finite-vector sums under the restricted `K_∞`-actions. -/
def HarrisCompactFamilyEquivalent {ι κ : Type*}
    (P : ι → RealRepresentation.{u,v,w,h} D C) (Q : κ → RealRepresentation.{u,v,w,h} D C) :
    Prop :=
  ∃ e : (∀ i, (P i).finitePart.toSubmodule) ≃ₗ[ℂ] (∀ j, (Q j).finitePart.toSubmodule),
    ∀ (k : K∞) v,
      e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j)

/-- An integral relation between restricted `K_∞`-actions, expressed by an
equivalence of the sums of the positive and negative terms with their multiplicities. -/
def HarrisCompactVirtualZero {ι : Type*} (P : ι → RealRepresentation.{u,v,w,h} D C)
    (a : ι → ℤ) : Prop :=
  HarrisCompactFamilyEquivalent D C
    (fun i : Σ j, Fin (a j).toNat => P i.1) (fun i : Σ j, Fin (-a j).toNat => P i.1)

/-- A basic trace expansion that also identifies the corresponding virtual
restriction to `K_∞`. Each proper family's imaginary constituents have the
same sum of restricted actions as at the zero relative parameter. The virtual
relation for `P` uses the same integer coefficients as the trace expansion, and
represents the restriction of each proper family by its constituents at zero. -/
def HarrisCompactBasicTraceExpansionStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    ¬ P.IsTempered μ →
    ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C) (a : Fin m → ℤ)
      (l : ℕ) (B : Fin l → BasicTraceFamily.{u,v,w,h} D C χ μ)
      (ν : (j : Fin l) → Fin (B j).dim → ℂ) (b : Fin l → ℤ),
      (∀ i, (Q i).IsTempered μ ∧ HasCentralCharacter σ (Q i).linearAction χ⁻¹) ∧
      (∀ j t, HarrisCompactFamilyEquivalent D C ((B j).constituent t) ((B j).constituent 0)) ∧
      HarrisCompactVirtualZero D C
        (Sum.elim (fun _ : Unit => P) (Sum.elim Q
          (fun x : Σ j, Fin ((B j).length 0) => (B x.1).constituent 0 x.2)))
        (Sum.elim (fun _ => 1) (Sum.elim (fun i => -a i) (fun x => -b x.1))) ∧
      ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
        ∀ c : Fin m → ℂ, (∀ i, (Q i).HasTrace μ f.toFun (c i)) →
          P.HasTrace μ f.toFun
            (∑ i, (a i : ℂ) * c i + ∑ j, (b j : ℂ) * (B j).trace f (ν j))

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Equivalent restricted finite-vector sums have the same total Euler characteristic. -/
theorem HarrisCompactFamilyEquivalent.sum_eulerPoincare_eq [FiniteDimensional L W]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → RealRepresentation.{u,v,w,h} D C} {Q : κ → RealRepresentation.{u,v,w,h} D C}
    (h : HarrisCompactFamilyEquivalent D C P Q) :
    ∑ i, eulerPoincare D C ρ (P i) = ∑ j, eulerPoincare D C ρ (Q j) := by
  obtain ⟨e, he⟩ := h
  exact sum_eulerPoincare_eq_of_compactIntertwiner D C ρ P Q e he

/-- An integral relation of restricted actions gives the same integral relation of
Euler–Poincaré characteristics. -/
theorem HarrisCompactVirtualZero.sum_eulerPoincare_eq_zero [FiniteDimensional L W]
    {ι : Type*} [Fintype ι] {P : ι → RealRepresentation.{u,v,w,h} D C}
    {a : ι → ℤ} (h : HarrisCompactVirtualZero D C P a) :
    ∑ i, (a i : ℂ) * eulerPoincare D C ρ (P i) = 0 := by
  have hsum := HarrisCompactFamilyEquivalent.sum_eulerPoincare_eq D C ρ h
  simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  calc
    ∑ i, (a i : ℂ) * eulerPoincare D C ρ (P i) =
        ∑ i, (((a i).toNat : ℂ) - ((-a i).toNat : ℂ)) * eulerPoincare D C ρ (P i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hcast : (a i : ℂ) = ((a i).toNat : ℂ) - ((-a i).toNat : ℂ) := by
        exact_mod_cast (Int.toNat_sub_toNat_neg (a i)).symm
      rw [hcast]
    _ = 0 := by simp only [sub_mul, Finset.sum_sub_distrib, hsum, sub_self]

private theorem basicTrace_eq_eulerAtZero [FiniteDimensional L W]
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁}
    (B : BasicTraceFamily.{u,v,w,h} D C χ μ)
    (hcompact : ∀ t, HarrisCompactFamilyEquivalent D C (B.constituent t) (B.constituent 0))
    (f : TestFunction σ χ) (hf : IsLeftCompactFinite D C f.toFun)
    (htemp : ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.IsTempered μ → P.HasTrace μ f.toFun (eulerPoincare D C ρ P))
    (ν : Fin B.dim → ℂ) : B.trace f ν = ∑ k, eulerPoincare D C ρ (B.constituent 0 k) := by
  let e₀ := ∑ k, eulerPoincare D C ρ (B.constituent 0 k)
  have hd : Differentiable ℂ (fun z => B.trace f z - e₀) :=
    (B.differentiable_trace f hf).sub (differentiable_const e₀)
  apply sub_eq_zero.mp
  refine eq_zero_of_differentiable_of_imaginary hd (fun t => ?_) ν
  simp only [mul_comm Complex.I, sub_eq_zero]
  exact (B.trace_imaginary f hf t (fun k => eulerPoincare D C ρ (B.constituent t k))
    (fun k => htemp _ (B.hasCentralCharacter_constituent t k) (B.isTempered_constituent t k))).trans
      (HarrisCompactFamilyEquivalent.sum_eulerPoincare_eq D C ρ (hcompact t))

/-- A common basic expansion of traces and restricted actions extends
Euler–Poincaré traces from the tempered spectrum. -/
def HarrisEulerPoincareTemperedExtensionReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisCompactBasicTraceExpansionStatement.{u,v,w,h} D C →
    HarrisEulerPoincareTemperedExtensionStatement.{u,v,w,a,h} D C ρ

theorem harrisEulerPoincareTemperedExtensionReduction [FiniteDimensional L W] :
    HarrisEulerPoincareTemperedExtensionReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hexp _hρ χ _hχ μ hμ f hf htemp P hP c hc
  by_cases ht : P.IsTempered μ
  · exact RealRepresentation.hasTrace_unique hc (htemp P hP ht)
  obtain ⟨m, Q, a, l, B, ν, b, hQ, hcompact, hvirtual, htrace⟩ := hexp χ μ hμ P hP ht
  have hB (j : Fin l) : (B j).trace f (ν j) = ∑ k, eulerPoincare D C ρ ((B j).constituent 0 k) :=
    basicTrace_eq_eulerAtZero D C ρ (B j) (hcompact j) f hf htemp (ν j)
  have herr := HarrisCompactVirtualZero.sum_eulerPoincare_eq_zero D C ρ hvirtual
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    Int.cast_one, one_mul, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Fintype.sum_sigma,
    ← Finset.mul_sum] at herr
  have hEuler : eulerPoincare D C ρ P =
      ∑ i, (a i : ℂ) * eulerPoincare D C ρ (Q i) + ∑ j, (b j : ℂ) * (B j).trace f (ν j) := by
    simp only [hB]
    linear_combination herr
  rw [hEuler]
  exact RealRepresentation.hasTrace_unique hc (htrace f hf _ (fun i => htemp _ (hQ i).2 (hQ i).1))

end Langlands.Shimura.KottwitzReal
