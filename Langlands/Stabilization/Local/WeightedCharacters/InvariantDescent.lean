import Langlands.Stabilization.Local.WeightedCharacters.LeviTriangle
import Langlands.Stabilization.Local.CompactTheta
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Descent of invariant weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer LeviTriangle MeasureTheory

universe u v w x r

variable {Λ : Type w} [SemilatticeSup Λ] [Fintype Λ] {A : Λ → Tests.{u,v}}
    {E : Type x} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Constant terms before and after passing to the orbital quotient. The
former may depend on auxiliary choices. The argument order is source, target. -/
structure ConstantTerms (A : Λ → Tests.{u,v}) where
  test : ∀ g l, (A g).Test →ₗ[ℂ] (A l).Test
  orbital : ∀ g l, (A g).Q →ₗ[ℂ] (A l).Q

namespace ConstantTerms

variable (D : ConstantTerms A) (V : Λ → Submodule ℝ E)

/-- Splitting of the constant term of the Levi maps, as used on p. 1185. -/
def Splitting (C : CompactSystem A) : Prop :=
  ∀ g p k, k ≤ p → p ≤ g → ∀ f, D.orbital p k (C.cφ p g f) =
    ∑ l, (dAbove V k g p l : ℂ) • C.cφ k l (D.test g l f)

/-- Descent of the non-invariant weighted character, extended by zero away
from the Levis above `m`. -/
def onTests (m : Λ) (J : ∀ g, (A g).Test →ₗ[ℂ] ℂ) (g : Λ) : (A g).Test →ₗ[ℂ] ℂ :=
  ∑ l, (d V g m l : ℂ) • (J l).comp (D.test g l)

/-- The analogous expression on orbital classes. -/
def onClasses (m : Λ) (I : CompactSystem.Row A ℂ) : CompactSystem.Row A ℂ :=
  fun g => ∑ l, (d V g m l : ℂ) • (I l).comp (D.orbital g l)

end ConstantTerms

/-- Mœglin–Waldspurger X.4.2, pp. 1184–1186. Invariantization commutes
with induction for compact characters and with descent along the height fibre
for ordinary Fourier coefficients. -/
def InvariantDescentStatement : Prop :=
  ∀ {Λ : Type w} [SemilatticeSup Λ] [Fintype Λ] {A : Λ → Tests.{u,v}}
    {E : Type x} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Λ → Submodule ℝ E) (m : Λ) (D : ConstantTerms A) (C : CompactSystem A),
    (∀ i j, V (i ⊔ j) = V i ⊔ V j) → D.Splitting V C →
    (∀ (J : ∀ g, (A g).Test →ₗ[ℂ] ℂ) (I : CompactSystem.Row A ℂ), C.Recursion J I →
      C.Recursion (D.onTests V m J) (D.onClasses V m I) ∧
      C.compactTheta (D.onTests V m J) = D.onClasses V m I) ∧
    ∀ {Y : Type r} [MeasurableSpace Y] (μ : Measure Y)
      (J : Y → ∀ g, (A g).Test →ₗ[ℂ] ℂ) (I : Y → CompactSystem.Row A ℂ)
      (Jind : ∀ g, (A g).Test →ₗ[ℂ] ℂ) (Iind : CompactSystem.Row A ℂ),
      (∀ y, C.Recursion (J y) (I y)) → C.Recursion Jind Iind →
      (∀ g l, d V g m l ≠ 0 →
        (∀ f, Integrable (fun y => J y l (D.test g l f)) μ) ∧
        (∀ q, Integrable (fun y => I y l (D.orbital g l q)) μ)) →
      (∀ g f, Jind g f = ∑ l, (d V g m l : ℂ) * ∫ y, J y l (D.test g l f) ∂μ) →
      ∀ g q, Iind g q = ∑ l, (d V g m l : ℂ) * ∫ y, I y l (D.orbital g l q) ∂μ

end Langlands.Stabilization.Local.WeightedCharacters
