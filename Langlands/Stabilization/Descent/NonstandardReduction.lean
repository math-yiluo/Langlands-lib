import Langlands.Stabilization.Descent.NonstandardCovolume
import Langlands.Stabilization.Descent.NonstandardProducts
import Langlands.Stabilization.Descent.SplittingTransfer

/-! # Nonstandard comparison through the covers and reduction of places -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard MeasureTheory Module
open scoped Classical TensorProduct

/-- Data for the computation of VII.9.5 after reducing the modified
Tamagawa factors to inverse covolumes on the two Levi subgroups. -/
structure Cover {Γ I Ω : Type} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (J : X →ₗ[ℂ] Y) (x : X) (y : Y) where
  E : Type
  F : Type
  [add₁ : NormedAddCommGroup E]
  [add₂ : NormedAddCommGroup F]
  [space₁ : NormedSpace ℝ E]
  [space₂ : NormedSpace ℝ F]
  [dim₁ : FiniteDimensional ℝ E]
  [dim₂ : FiniteDimensional ℝ F]
  [meas₁ : MeasurableSpace E]
  [meas₂ : MeasurableSpace F]
  [borel₁ : BorelSpace E]
  [borel₂ : BorelSpace F]
  μ : Measure E
  ν : Measure F
  [haar₁ : μ.IsAddHaarMeasure]
  [haar₂ : ν.IsAddHaarMeasure]
  Λ₁ : Submodule ℤ E
  Λ₂ : Submodule ℤ F
  [disc₁ : DiscreteTopology Λ₁]
  [disc₂ : DiscreteTopology Λ₂]
  [lattice₁ : IsZLattice ℝ Λ₁]
  [lattice₂ : IsZLattice ℝ Λ₂]
  b₁ : Basis ↥(D.leviᶜ) ℤ Λ₁
  b₂ : Basis ↥(D.leviᶜ) ℤ Λ₂
  j : E ≃L[ℝ] F
  preserves : MeasurePreserving j μ ν
  diagonal : ∀ u, j (b₁ u) = (D.b u : ℝ) • (b₂ u : F)
  Xsc : ModuleCat.{0} ℂ
  Ysc : ModuleCat.{0} ℂ
  Jsc : Xsc →ₗ[ℂ] Ysc
  ι₁ : Xsc →ₗ[ℂ] X
  ι₂ : Ysc →ₗ[ℂ] Y
  compatible : ∀ z, J (ι₁ z) = ι₂ (Jsc z)
  δ₁ : Xsc
  δ₂ : Ysc
  comparison : Jsc δ₁ = δ₂
  push₁ : (ZLattice.covolume Λ₁ μ : ℂ) • x = ι₁ δ₁
  push₂ : (ZLattice.covolume Λ₂ ν : ℂ) • y = ι₂ δ₂

/-- One pair of matching Levi summands of VII.9.6 (2). The tensor at
the larger set of places is grouped into the extra and retained factors. -/
structure Summand (U : Type) [Fintype U] {Z Z' : ModuleCat.{0} ℂ} (t : Z →ₗ[ℂ] Z') where
  Γ : Type
  I : Type
  Ω : Type
  [group : Group Γ]
  [finite : Finite Γ]
  [finiteI : Finite I]
  [finiteΩ : Fintype Ω]
  D : DualCenterData Γ I Ω
  N : D.Clearing
  M : U → ModuleCat.{0} ℂ
  M' : U → ModuleCat.{0} ℂ
  Y : ModuleCat.{0} ℂ
  Y' : ModuleCat.{0} ℂ
  j : ∀ v, M v →ₗ[ℂ] M' v
  k : Y →ₗ[ℂ] Y'
  x : (⨂[ℂ] v, ↥(M v)) ⊗[ℂ] Y
  x' : (⨂[ℂ] v, ↥(M' v)) ⊗[ℂ] Y'
  full : D.levi = Set.univ → TensorProduct.map (PiTensorProduct.map j) k x = x'
  proper : D.levi ≠ Set.univ →
    Nonempty (Cover D (TensorProduct.map (PiTensorProduct.map j) k) x x')
  i : Y →ₗ[ℂ] Z
  i' : Y' →ₗ[ℂ] Z'
  induces : ∀ y, t (i y) = i' (k y)
  R : Type
  R' : Type
  [finiteR : Fintype R]
  [finiteR' : Fintype R']
  b : R ≃ R'
  S : R → Square N U
  a : R → ∀ v, M v →ₗ[ℂ] ℂ
  a' : R' → ∀ v, M' v →ₗ[ℂ] ℂ
  s : (⨂[ℂ] v, ↥(M v)) →ₗ[ℂ] ℂ
  s' : (⨂[ℂ] v, ↥(M' v)) →ₗ[ℂ] ℂ
  splits : Splits s (fun r => (S r).first) a
  splits' : Splits s' (fun r => (S (b.symm r)).second) a'
  compares : ∀ r v y, a r v y = (((S r).P v).coefficient : ℂ) * a' (b r) v (j v y)

attribute [instance] Summand.group Summand.finite Summand.finiteI Summand.finiteΩ

def NonstandardReductionStatement : Prop :=
  (∀ {Γ I Ω : Type} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    {D : DualCenterData Γ I Ω} (N : D.Clearing) {X Y : Type}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (J : X →ₗ[ℂ] Y) (x : X) (y : Y), Cover D J x y → (N.coefficient : ℂ) • J x = y) ∧
  ∀ {U L : Type} [Fintype U] [Fintype L] {Z Z' : ModuleCat.{0} ℂ} (t : Z →ₗ[ℂ] Z')
    (P : L → Summand U t) (w : L → ℂ) (z : Z) (z' : Z'),
    z = ∑ l, w l • splittingContract (P l).s (P l).i (P l).x →
    z' = ∑ l, w l • splittingContract (P l).s' (P l).i' (P l).x' →
    (∀ l, ((P l).N.coefficient : ℂ) •
      TensorProduct.map (PiTensorProduct.map (P l).j) (P l).k (P l).x = (P l).x') ∧
    t z = z'

end Langlands.Stabilization.Descent.Nonstandard
