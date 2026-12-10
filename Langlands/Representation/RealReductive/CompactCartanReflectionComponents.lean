import Langlands.Representation.RealReductive.CompactCartanRootReflection
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.ProductExpChart

/-! # Compact root reflections on the kernel of a root character -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

/-- A Cartan point in the kernel of the root character commutes with the reflection
exponential constructed from that root plane. -/
theorem commute_compactCartanRootReflectionRepresentative
    (hh : R.IsThetaStableCartan h) {α : h →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot h α) {X Y : R.lieAlgebra}
    (hE : (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h α)
    (c : R.cartanSubgroup h) (hc : R.cartanRootCharacter h α c = 1) :
    Commute ((c : R.zeroGroup) : G) (R.compactCartanRootReflectionRepresentative α X) := by
  have hAd := R.complexAdjoint_eq_smul_of_mem_cartanRootSpace hh hα c hE
  rw [hc, Units.val_one, one_smul] at hAd
  have hX : R.adjoint ((c : R.zeroGroup) : G) X = X := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hAd
  unfold compactCartanRootReflectionRepresentative
  rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← R.exp_adjoint_eq, map_smul, hX]

/-- The remainder after removing the lifted root phase from a point of the ρ-cover. -/
def rhoCoverRootPhaseRemainder (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (x : R.rhoCover h P) : R.rhoCover h P :=
  (R.rhoCoverExp hR hh hP (R.cartanRootPhase hh.1 hα x.val.1))⁻¹ * x

/-- Every point of the ρ-cover of an elliptic Cartan factors as a lifted coroot exponential
times a point above the kernel of the root character. -/
theorem exists_rhoCoverExp_cartanRootPhase_mul (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (ha : R.rootPairing h α α ≠ 0)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (x : R.rhoCover h P) :
    ∃ c : R.rhoCover h P, R.cartanRootCharacter h α c.val.1 = 1 ∧
      x = R.rhoCoverExp hR hh.1 hP (R.cartanRootPhase hh.1.1 hα x.val.1) * c := by
  let e := R.rhoCoverExp hR hh.1 hP (R.cartanRootPhase hh.1.1 hα x.val.1)
  have he : R.cartanRootCharacter h α e.val.1 = R.cartanRootCharacter h α x.val.1 :=
    R.cartanRootCharacter_cartanRootPhase hR hI hh hα ha x.val.1
  refine ⟨R.rhoCoverRootPhaseRemainder hR hh.1 hα hP x, ?_, ?_⟩
  · change R.cartanRootCharacter h α (e.val.1⁻¹ * x.val.1) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  · change x = e * (e⁻¹ * x)
    rw [mul_inv_cancel_left]

end Langlands.RealReductive.RealReductiveGroup
