import Langlands.Representation.Hecke.GelfandTrick
import Langlands.Group.GL.Maps
import Langlands.Group.GL.CartanProof

/-!
# Commutativity of the Hecke algebra of the integral matrices of `GL_m`

Let `F` be a topological field with a valuation `v` and a uniformizing element, and let `K` be a
compact open subgroup of `GL_m(F)` consisting of the invertible matrices that are integral
together with their inverses. By the Cartan decomposition and Gelfand's trick for the inverse
transpose, the Hecke algebra of `K`-bi-invariant functions is commutative.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Hecke

open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa

universe uF uΓ uV

variable {F : Type uF} [Field F] {Γ₀ : Type uΓ} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation F Γ₀)

/-- The inverse transpose of an integral invertible matrix is integral. -/
theorem inverseTranspose_mem_integralRange {m : ℕ} {g : Matrix.GeneralLinearGroup (Fin m) F}
    (hg : g ∈ integralRange v m) : inverseTranspose m F g ∈ integralRange v m := by
  obtain ⟨k, rfl⟩ := hg
  refine ⟨inverseTranspose m v.integer k, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [inverseTranspose_entry]
  change v.integer.subtype (inverseTranspose m v.integer k i j) = _
  rw [inverseTranspose_entry, ← map_inv]
  rfl

/-- By the Cartan decomposition, the inverse transpose sends every element of `GL_m(F)` into the
double coset of its inverse under the integral matrices. -/
theorem inverseTranspose_mem_doubleCoset_inv {ϖ : Fˣ} (hϖ : IsUniformizingElement v ϖ) (m : ℕ)
    (x : Matrix.GeneralLinearGroup (Fin m) F) :
    ∃ k₁ ∈ integralRange v m, ∃ k₂ ∈ integralRange v m,
      inverseTranspose m F x = k₁ * x⁻¹ * k₂ := by
  obtain ⟨lam, -, k₁, hk₁, k₂, hk₂, hx⟩ := Cartan.exists_cartan hϖ m x
  have htorus : inverseTranspose m F (torus ϖ lam) = (torus ϖ lam)⁻¹ := by
    apply Units.ext
    rw [inverseTranspose_coe, torus_inv_val, Matrix.diagonal_transpose]
  refine ⟨inverseTranspose m F k₁ * k₂,
    mul_mem (inverseTranspose_mem_integralRange v hk₁) hk₂,
    k₁ * inverseTranspose m F k₂, mul_mem hk₁ (inverseTranspose_mem_integralRange v hk₂), ?_⟩
  rw [hx, map_mul, map_mul, htorus]
  group

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- **Gelfand's theorem for `GL_m`.** The Hecke algebra of a compact open subgroup `K` of
`GL_m(F)` whose elements are the integral invertible matrices is commutative. -/
theorem HeckeAlgebra.Corner.mul_comm_of_integralRange {ϖ : Fˣ}
    (hϖ : IsUniformizingElement v ϖ) (m : ℕ)
    [MeasurableSpace (Matrix.GeneralLinearGroup (Fin m) F)]
    [BorelSpace (Matrix.GeneralLinearGroup (Fin m) F)]
    [LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin m) F)]
    (μ : Measure (Matrix.GeneralLinearGroup (Fin m) F)) [μ.IsHaarMeasure] [μ.Regular]
    (K : OpenSubgroup (Matrix.GeneralLinearGroup (Fin m) F))
    (hK : IsCompact (K : Set (Matrix.GeneralLinearGroup (Fin m) F)))
    (hKv : ∀ g, g ∈ K ↔ g ∈ integralRange v m)
    (f g : HeckeAlgebra.Corner μ K hK) : f * g = g * f := by
  have hpre : inverseTransposeContinuous m F ⁻¹'
      (K : Set (Matrix.GeneralLinearGroup (Fin m) F)) = K := by
    ext x
    constructor
    · intro hx
      have h := inverseTranspose_mem_integralRange v ((hKv _).mp hx)
      rw [inverseTransposeContinuous_apply, inverseTranspose_involutive] at h
      exact (hKv x).mpr h
    · intro hx
      exact (hKv _).mpr (inverseTranspose_mem_integralRange v ((hKv x).mp hx))
  refine HeckeAlgebra.Corner.mul_comm_of_measurePreserving μ K hK (inverseTransposeContinuous m F)
    (measurePreserving_of_preimage_eq μ K hK _ hpre) ?_ f g
  intro x
  obtain ⟨k₁, hk₁, k₂, hk₂, hx⟩ := inverseTranspose_mem_doubleCoset_inv v hϖ m x
  exact ⟨⟨k₁, (hKv k₁).mpr hk₁⟩, ⟨k₂, (hKv k₂).mpr hk₂⟩, hx⟩

end Langlands.Hecke
