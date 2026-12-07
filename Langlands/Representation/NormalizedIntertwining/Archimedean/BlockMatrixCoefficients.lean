import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Matrix coefficients of the archimedean blocks

For a block `b` of `GL_n(F)`, `F = ℝ` or `ℂ`, whose `(𝔤, K)`-module is irreducible and
admissible, with a positive definite `K`-invariant Hermitian form `h` that is skew under
`𝔤𝔩_n(F)`, `BlockMatrixCoefficientStatement` asks that `h(u, ·)` be an integral over finitely
many right `K`-orbits on the `K`-finite functions, and that these integrals, evaluated on right
translates, be the matrix coefficients of a unitary representation: Hermitian symmetric and
bounded by the norms. The module states the proposition and proves nothing. See the paired
Markdown.
-/

noncomputable section

open scoped TensorProduct
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n : ℕ}

/-- The functional `φ ↦ ∑_y ∫_K θ_y(k) φ(y k) dk` on functions on `GL_n(F)`, for a finitely
supported family `θ` of continuous functions on `K = O(n)` or `U(n)` indexed by the points of
`GL_n(F)` and a measure `μK` on `K`: an integral of `φ` over the finitely many orbits `y K`. -/
def orbitFunctional [MeasurableSpace (unitaryCompact F n)] (μK : Measure (unitaryCompact F n))
    (θ : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ))
    (φ : Langlands.GeneralLinear n F → ℂ) : ℂ :=
  θ.sum fun y ξ => ∫ k, ξ k * φ (y * (k : Langlands.GeneralLinear n F)) ∂μK

variable (F) in
/-- Matrix coefficients of the irreducible admissible blocks of `GL_n(F)` with an invariant
positive form `h` (positive definite, `K`-invariant, skew under `𝔤𝔩_n(F)`), for every Haar
measure `μK` on `K`. Write `Λ_θ` for `orbitFunctional μK θ`.

(i) For every `K`-finite `u` there is `θ` with `h(u, v) = Λ_θ(v)` for every `K`-finite `v`.

For all `K`-finite `u`, `v`, all `θ_u`, `θ_v` with this property for `u` and for `v`, and every
`x ∈ GL_n(F)`, with `R(x) φ = φ(· x)`:

(ii) `Λ_{θ_u}(R(x) v) = conj Λ_{θ_v}(R(x⁻¹) u)`;

(iii) `|Λ_{θ_u}(R(x) v)| ≤ ‖u‖ ‖v‖` for the norms `‖w‖ = √(h(w, w))`. -/
def BlockMatrixCoefficientFor : Prop :=
  ∀ (n : ℕ) (b : Block F n), b.IsIrreducibleAdmissible →
    ∀ h : InvariantPositiveForm b.gkRep,
      (∀ (X : Matrix (Fin n) (Fin n) F) (v w : b.KFinite),
        h.inner (b.gkLie (1 ⊗ₜ X) v) w + h.inner v (b.gkLie (1 ⊗ₜ X) w) = 0) →
      letI : MeasurableSpace (unitaryCompact F n) := borel _
      ∀ (μK : Measure (unitaryCompact F n)), μK.IsHaarMeasure →
        (∀ u : b.KFinite, ∃ θ : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ),
          ∀ v : b.KFinite,
            h.inner u v = orbitFunctional μK θ (v : Langlands.GeneralLinear n F → ℂ)) ∧
        ∀ (u v : b.KFinite) (θu θv : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ)),
          (∀ w : b.KFinite,
            h.inner u w = orbitFunctional μK θu (w : Langlands.GeneralLinear n F → ℂ)) →
          (∀ w : b.KFinite,
            h.inner v w = orbitFunctional μK θv (w : Langlands.GeneralLinear n F → ℂ)) →
          ∀ x : Langlands.GeneralLinear n F,
            orbitFunctional μK θu (fun y => (v : Langlands.GeneralLinear n F → ℂ) (y * x)) =
                starRingEnd ℂ (orbitFunctional μK θv
                  (fun y => (u : Langlands.GeneralLinear n F → ℂ) (y * x⁻¹))) ∧
              ‖orbitFunctional μK θu (fun y => (v : Langlands.GeneralLinear n F → ℂ) (y * x))‖ ≤
                Real.sqrt (h.inner u u).re * Real.sqrt (h.inner v v).re

/-- The matrix coefficients of the irreducible admissible blocks with invariant positive forms,
for `GL_n(ℝ)` and for `GL_n(ℂ)`. -/
def BlockMatrixCoefficientStatement : Prop :=
  BlockMatrixCoefficientFor ℝ ∧ BlockMatrixCoefficientFor ℂ

end Langlands.NormalizedIntertwining.Archimedean
