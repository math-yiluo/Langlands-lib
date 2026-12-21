import Langlands.Stabilization.Local.Weighted.Expansions.Lattice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The real separation lemma for a single root lattice -/

noncomputable section

open Filter MeasureTheory Langlands.Stabilization.Local.Weighted.Expansions
open Langlands.Endoscopy.Weighted.LogGerm (Permitted)
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.Separation

variable {I : Type} [Fintype I]

/-- Logarithm of the character in exponential coordinates. The common scale
allows the use of integral coordinates after clearing denominators. -/
def pairing (s : ℝ) (α : I → ℤ) (H : EuclideanSpace ℝ I) : ℝ :=
  s * ∑ i, (α i : ℝ) * H i

/-- Product `u_α(exp H)` attached to a family of roots. -/
def monomial (s : ℝ) {n : ℕ} (α : Fin n → I → ℤ) (H : EuclideanSpace ℝ I) : ℂ :=
  ∏ i, let x := pairing s (α i) H
       (Real.log |Real.exp x - Real.exp (-x)| : ℂ)

/-- Germs at the identity, using the exponential chart and almost everywhere equality. -/
def atIdentity (I : Type) [Fintype I] : Filter (EuclideanSpace ℝ I) :=
  𝓝 0 ⊓ ae volume

/-- The complex linear map taking a representative to its germ. -/
def germ (I : Type) [Fintype I] :
    (EuclideanSpace ℝ I → ℂ) →ₗ[ℂ] Germ (atIdentity I) ℂ where
  toFun := Germ.ofFun
  map_add' := Germ.coe_add
  map_smul' := Germ.coe_smul

/-- Logarithmic products from a single integral lattice class, before passing to germs. -/
def representatives (s : ℝ) (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    Submodule ℂ (EuclideanSpace ℝ I → ℂ) :=
  Submodule.span ℂ {u | ∃ α : Fin n → I → ℤ, Permitted S α ∧ lattice α = J ∧ u = monomial s α}

/-- The space `U_J` of MW V.2.3 in exponential coordinates. -/
def U (s : ℝ) (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    Submodule ℂ (Germ (atIdentity I) ℂ) :=
  (representatives s S n J).map (germ I)

/-- The inequalities `|α(exp H) - 1| > C ‖H‖` from the group definition. -/
def domain (s : ℝ) (S : Finset (I → ℤ)) (C : ℝ) : Set (EuclideanSpace ℝ I) :=
  {H | ∀ α ∈ S, C * ‖H‖ < |Real.exp (pairing s α H) - 1|}

/-- Equivalence to a constant with a common positive exponent for all domains. -/
def EquivalentToConstant (s : ℝ) (S : Finset (I → ℤ)) (u : EuclideanSpace ℝ I → ℂ)
    (z : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ H in 𝓝[domain s S C] (0 : EuclideanSpace ℝ I), ‖u H - z‖ ≤ B * ‖H‖ ^ r

/-- MW V.2.3 and its scaled variants. The positive length expresses properness
of the Levi. All monomials of the germ come from the same lattice. -/
def SeparationStatement (I : Type) [Fintype I] (s : ℝ) (S : Finset (I → ℤ)) (n : ℕ) : Prop :=
  s ≠ 0 → (0 : I → ℤ) ∉ S → 0 < n →
    ∀ J ∈ classes S n, ∀ (u : EuclideanSpace ℝ I → ℂ) (z : ℂ),
      germ I u ∈ U s S n J → EquivalentToConstant s S u z → germ I u = 0 ∧ z = 0

end Langlands.Stabilization.Local.WeightedReal.Separation
