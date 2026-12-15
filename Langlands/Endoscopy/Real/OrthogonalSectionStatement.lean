import Langlands.Endoscopy.Real.EvenParameterCentralizerStatement
import Langlands.Weil.Archimedean

/-! # Sections of the even orthogonal L-group and their centralizers -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean

universe u

/-- Homomorphic sections for the action via `χ`. -/
abbrev OrthogonalSection (m : ℕ) {Γ : Type u} [Group Γ] (χ : Γ →* ℤˣ) :=
  {φ : Γ →* dual m ⋊[EvenOrthogonal.twist m χ] Γ // SemidirectProduct.rightHom.comp φ = MonoidHom.id Γ}

/-- Orthogonal representations of prescribed determinant. -/
abbrev OrthogonalImage (m : ℕ) {Γ : Type u} [Group Γ] (χ : Γ →* ℤˣ) :=
  {ρ : Γ →* full m (1 : ℂˣ) // ∀ γ, (det m (1 : ℂˣ) (ρ γ)).val = ((χ γ : ℤ) : ℂ)}

namespace OrthogonalSection

variable {m : ℕ} {Γ : Type u} [Group Γ] {χ : Γ →* ℤˣ} (φ : OrthogonalSection m χ)

/-- The standard orthogonal realization. -/
def toFull := (standard m χ).comp φ.val

/-- The centralizer in the dual group, defined using the section itself. -/
abbrev dualCentralizer :=
  (Subgroup.centralizer (Set.range φ.val)).comap SemidirectProduct.inl

/-- The component `a` acting on the dual part of `φ` carries it to `ψ` up to
conjugation by `h` in the L-group. -/
def Intertwines (ψ : OrthogonalSection m χ) (h : dual m) (a : ℤˣ) : Prop :=
  ∀ γ, h * dualAction m a (φ.val γ).left = (ψ.val γ).left * EvenOrthogonal.twist m χ γ h

/-- Stability of the dual conjugacy class under the nontrivial component. -/
def Stable : Prop := ∃ h, φ.Intertwines φ h (-1)

end OrthogonalSection

/-- The real discriminant character on the Weil group. -/
def realDiscriminant (d : ℝˣ) (r : ℂ) (hr : r ^ 2 = algebraMap ℝ ℂ d.val) : RealWeil →* ℤˣ :=
  (discrSign d r hr).comp RealWeil.toGalois.toMonoidHom

/-- Comparison of the two realizations, including transporters and centralizers. -/
def OrthogonalSectionStatement : Prop :=
  ∀ (m : ℕ) {Γ : Type u} [Group Γ] (χ : Γ →* ℤˣ),
    (∃ e : OrthogonalSection m χ ≃ OrthogonalImage m χ, ∀ φ, (e φ).val = φ.toFull) ∧
    ∀ φ : OrthogonalSection m χ,
      φ.dualCentralizer = specialParameterCentralizer φ.toFull ∧
      (∀ (ψ : OrthogonalSection m χ) (s : dual m ⋊[dualAction m] ℤˣ),
        (∀ γ, assemble m (1 : ℂˣ) s * φ.toFull γ = ψ.toFull γ * assemble m (1 : ℂˣ) s) ↔
          φ.Intertwines ψ s.left s.right) ∧
      (∀ s : dual m ⋊[dualAction m] ℤˣ,
        assemble m (1 : ℂˣ) s ∈ fullParameterCentralizer φ.toFull ↔
          φ.Intertwines φ s.left s.right) ∧
      (HasStableOrthogonalClass φ.toFull ↔ φ.Stable)

/-- The finite, stable case of the comparison for a real Weil section. -/
theorem OrthogonalSectionStatement.real_centralizer
    (hs : OrthogonalSectionStatement.{0}) (hc : EvenParameterCentralizerStatement.{0, 0})
    {m : ℕ} {d : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ d.val}
    (φ : OrthogonalSection m (realDiscriminant d r hr))
    (hf : Finite φ.dualCentralizer) (ha : φ.Stable) :
    Finite (fullParameterCentralizer φ.toFull) ∧
    IsMulCommutative (fullParameterCentralizer φ.toFull) ∧
    Function.Surjective (parameterComponent φ.toFull) := by
  obtain ⟨hk, _, _, he⟩ := (hs m _).2 φ
  rw [hk] at hf
  obtain ⟨_, _, hq, h⟩ := hc φ.toFull
  exact ⟨(h hf).1, (h hf).2.1, hq.mpr (he.mpr ha)⟩

end Langlands.Endoscopy.Real
