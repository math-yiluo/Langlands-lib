import Langlands.Endoscopy.Archimedean.CompactTransfer
import Langlands.Endoscopy.Archimedean.PaleyWienerProjection

/-! # Spectral type projections on the product of the Levi spaces -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer

universe l i x w v

namespace PW.Levi

variable {L : Type l} {I : L → Type i} (P : ∀ a, PW.Data (I a))
  {X : Type x} (μ : ∀ a, I a → X)

/-- One Paley–Wiener family for each Levi. -/
abbrev Families := ∀ a, (P a).Space

/-- Invariants for the Weyl action on the product of the Levi spaces. -/
def fixed {W : Type w} [Group W] (ρ : W →* (Families P ≃L[ℂ] Families P)) :
    Submodule ℂ (Families P) where
  carrier := {f | ∀ σ, ρ σ f = f}
  zero_mem' σ := map_zero (ρ σ)
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  smul_mem' c _ hf σ := by rw [map_smul, hf σ]

theorem mem_fixed {W : Type w} [Group W] (ρ : W →* (Families P ≃L[ℂ] Families P))
    {f : Families P} : f ∈ fixed P ρ ↔ ∀ σ, ρ σ f = f := Iff.rfl

/-- Scalar evaluations are indexed by the Levi, the basis element and the twist. -/
abbrev Point := Σ a, (P a).Point

def values : Families P →ₗ[ℂ] (Point P → ℂ) where
  toFun f y := (P y.1).read (f y.1) y.2.1 y.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The ambient spectral type of a basis element does not vary with the twist. -/
def label (y : Point P) : X := μ y.1 y.2.1

/-- Continuous coordinate projection retaining a set of ambient spectral types. -/
def project (s : Set X) : Families P →L[ℂ] Families P :=
  ContinuousLinearMap.pi fun a =>
    ((P a).project (μ a ⁻¹' s)).comp (ContinuousLinearMap.proj a)

/-- The scalar transform obtained from a map to the product of the Levi spaces. -/
def spectrum {V : Type v} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] Families P) : Spectrum V where
  Point := Point P
  Label := X
  label := label P μ
  transform := (values P).comp Φ

/-- The action at each coordinate is a finite combination of scalar evaluations
with the same ambient spectral type. A change of parameter is allowed. -/
def PreservesTypes (u : Families P ≃L[ℂ] Families P) : Prop :=
  ∀ y : Point P, ∃ c : Point P →₀ ℂ,
    (∀ z ∈ c.support, label P μ z = label P μ y) ∧
    ∀ f, values P (u f) y = ∑ z ∈ c.support, c z * values P f z

end PW.Levi

namespace PW
open Levi

/-- Spectral projections commute with the Weyl action and can be realized on
tests once the transform has exactly the invariant families as its image. -/
def WeylTruncationStatement : Prop :=
  ∀ {L : Type l} {I : L → Type i} (P : ∀ a, PW.Data (I a))
    {X : Type x} (μ : ∀ a, I a → X)
    {W : Type w} [Group W] (ρ : W →* (Families P ≃L[ℂ] Families P)),
    (∀ σ, PreservesTypes P μ (ρ σ)) →
    (∀ (s : Set X) (σ : W) (f : Families P),
      project P μ s (ρ σ f) = ρ σ (project P μ s f)) ∧
    (∀ (s : Set X) (f : Families P), project P μ s (project P μ s f) = project P μ s f) ∧
    (∀ (s : Set X), ∃ p : fixed P ρ →L[ℂ] fixed P ρ,
      ∀ f : fixed P ρ, (p f).val = project P μ s f.val) ∧
    (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (Φ : V →ₗ[ℂ] Families P),
      LinearMap.range Φ = fixed P ρ →
      (spectrum P μ Φ).AllowsCuts)

end PW
end Langlands.Endoscopy.Archimedean
