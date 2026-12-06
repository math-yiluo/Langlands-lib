import Langlands.Algebra.FiniteCharacterFibre
import Langlands.Algebra.ParabolicCenterProjectionFiniteProof
import Langlands.Shimura.Unitary.HarrisWittLevi
import Mathlib.Algebra.Lie.LieTheorem

/-! # Finite fibres of the Harris parabolic centre projection -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open LieAlgebra Langlands.Algebra
open Langlands.Algebra.ParabolicCenterProjection
  (parabolicCenterProjectionFinite positiveRightIdeal)

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem scalar_ideal_action_of_surjective {g V : Type*}
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (J : LieIdeal ℂ g) [IsSolvable J]
    (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hπ : Function.Surjective π) (x : J) :
    ∃ c : ℂ, π x = c • 1 := by
  let _ : LieRingModule g V := LieRingModule.compLieHom V π
  let _ : LieModule ℂ g V := LieModule.compLieHom V π
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable
    (k := ℂ) (L := J) (V := V)
  let W := LieModule.weightSpaceOfIsLieTower (L := g) ℂ V χ
  let _ : Nontrivial W := hχ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hw' : (w : V) ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨q, hq⟩ := Module.Projective.exists_dual_eq_one ℂ hw'
  have hfull (v : V) : v ∈ W := by
    obtain ⟨y, hy⟩ := hπ (q.smulRight v)
    have hyw : ⁅y, (w : V)⁆ ∈ W := W.lie_mem w.2
    change π y (w : V) ∈ W at hyw
    simpa only [hy, LinearMap.smulRight_apply, hq, one_smul] using hyw
  refine ⟨χ x, ?_⟩
  apply LinearMap.ext
  intro v
  have hv := hfull v
  change v ∈ LieModule.weightSpace V (χ : J → ℂ) at hv
  exact ((LieModule.mem_weightSpace (χ : J → ℂ) v).mp hv) x

variable {I : Type*} [DecidableEq I] (r : ℕ)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Evaluation at one matrix place of the Harris Lie algebra. -/
def harrisMatrixCoordinateLie (i : I) : 𝔤 →ₗ⁅ℂ⁆ Mat where
  toFun X := X.matrices i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem harrisMatrixCoordinateLie_surjective (i : I) :
    Function.Surjective (harrisMatrixCoordinateLie r i) := by
  intro X
  refine ⟨HarrisLieAlgebra.mk 0 (Pi.single i X), ?_⟩
  change Pi.single (M := fun _ : I => Mat) i X i = X
  simp

variable [Fintype I]

theorem harrisLieAlgebra_radical_eq_center : radical ℂ 𝔤 = center ℂ 𝔤 := by
  let _ : FiniteDimensional ℂ 𝔤 := (inferInstance : FiniteDimensional ℂ (ℂ × (I → Mat)))
  apply le_antisymm ?_ (center_le_radical ℂ 𝔤)
  intro x hx y
  apply HarrisLieAlgebra.ext
  · change y.factor * x.factor - x.factor * y.factor = 0
    rw [mul_comm, sub_self]
  · funext i
    let e : Mat ≃ₐ[ℂ] Module.End ℂ (Fin (r + 2) → ℂ) := Matrix.toLinAlgEquiv'
    let π := e.toAlgHom.toLieHom.comp (harrisMatrixCoordinateLie r i)
    have hπ : Function.Surjective π :=
      e.surjective.comp (harrisMatrixCoordinateLie_surjective r i)
    obtain ⟨c, hc⟩ := scalar_ideal_action_of_surjective (radical ℂ 𝔤) π hπ ⟨x, hx⟩
    have hcx : π x = c • 1 := hc
    have hz : π ⁅y, x⁆ = 0 := by
      rw [π.map_lie, hcx, Ring.lie_def, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
    apply e.injective
    change e ((⁅y, x⁆).matrices i) = e (0 : Mat)
    rw [map_zero]
    exact hz

variable (d : I)

theorem harrisWittCenterProjection_finite
    (p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U (harrisWittLevi d r)))
    (hp : ∀ z : Subalgebra.center ℂ (U 𝔤),
      (z : U 𝔤) - Langlands.Algebra.LieEnvelopingEquiv.map (harrisWittLevi d r).incl
        (p z : U (harrisWittLevi d r)) ∈ positiveRightIdeal (harrisWittSplitElement d r)) :
    p.Finite := by
  let _ : FiniteDimensional ℂ 𝔤 := (inferInstance : FiniteDimensional ℂ (ℂ × (I → Mat)))
  exact parabolicCenterProjectionFinite 𝔤 (harrisWittLevi d r) (harrisWittLevi d r).incl
    (harrisWittSplitElement d r) (harrisLieAlgebra_radical_eq_center (I := I) r)
    (span_integral_harrisWittSplit_eigenvectors d r) Subtype.val_injective (by
      intro X
      constructor
      · rintro ⟨Y, rfl⟩
        exact Y.2
      · intro h
        exact ⟨⟨X, h⟩, rfl⟩) p hp

theorem harrisWittCenterProjection_finite_characterFibre
    (p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U (harrisWittLevi d r)))
    (hp : ∀ z : Subalgebra.center ℂ (U 𝔤),
      (z : U 𝔤) - Langlands.Algebra.LieEnvelopingEquiv.map (harrisWittLevi d r).incl
        (p z : U (harrisWittLevi d r)) ∈ positiveRightIdeal (harrisWittSplitElement d r))
    (κ : Subalgebra.center ℂ (U 𝔤) → ℂ) :
    (characterFibre p κ).Finite :=
  finite_characterFibre p (harrisWittCenterProjection_finite r d p hp) κ

end Langlands.Shimura
