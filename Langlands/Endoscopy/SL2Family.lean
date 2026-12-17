import Langlands.Endoscopy.SL2Model
import Mathlib.Analysis.Analytic.Basic

/-! # Holomorphic sections of the rank-one principal series -/

noncomputable section

open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SL2

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

/-- A pointwise entire family of sections with a common open right stabilizer. -/
def IsFamily (χ : Quasicharacter F) (f : ℂ → G F → ℂ) : Prop :=
  (∀ s, IsSection χ s (f s)) ∧
  (∀ g, AnalyticOnNhd ℂ (fun s => f s g) Set.univ) ∧
  ∃ K : OpenSubgroup (G F), ∀ s (k : K) g, f s (g * k.val) = f s g

/-- Every section occurs in a holomorphic family. Vanishing on the closed
cell gives a finite expansion in fixed tests with entire coefficients. -/
def FamilyStatement (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (χ : Quasicharacter F) : Prop :=
  (∀ (s : ℂ) (f : G F → ℂ), IsSection χ s f → f 1 = 0 →
    ∃ φ : SchwartzBruhat F, f = test χ s φ) ∧
  (∀ φ : SchwartzBruhat F, IsFamily χ (fun s => test χ s φ)) ∧
  (∀ (s : ℂ) (v : G F → ℂ), IsSection χ s v →
    ∃ f : ℂ → G F → ℂ, IsFamily χ f ∧ f s = v) ∧
  (∀ f, IsFamily χ f → ∀ h : G F, IsFamily χ (fun s g => f s (g * h))) ∧
  ∀ f, IsFamily χ f → (∀ s, f s 1 = 0) →
    ∃ (n : ℕ) (φ : Fin n → SchwartzBruhat F) (a : Fin n → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧
      ∀ s b, f s (chart b) = ∑ i, a i s * φ i b

end Langlands.Endoscopy.SL2
