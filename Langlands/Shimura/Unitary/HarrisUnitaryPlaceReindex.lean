import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm

/-! # Reindexing the real places of the Harris unitary group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J] {d : I}

local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "U[" i "]" => HarrisUnitaryGroup n _ i
local notation "K[" i "]" => harrisUnitaryCompact n _ i
local notation "σ" i => harrisArchimedeanInvolution n _ i

private def placeReindex (e : I ≃ J) : (I → B) ≃ₐ[ℝ] (J → B) :=
  AlgEquiv.piCongrLeft' ℝ (fun _ => B) e

private theorem placeReindex_involution (e : I ≃ J) (X : I → B) :
    (σ (e d)) (placeReindex e X) = placeReindex e ((σ d) X) := by
  funext j
  change signatureAdjoint n (if j = e d then n - 1 else n) (X (e.symm j)) =
    signatureAdjoint n (if e.symm j = d then n - 1 else n) (X (e.symm j))
  simp only [e.symm_apply_eq]

private theorem mem_unitary_placeReindex (e : I ≃ J) (x : (I → B)ˣ) :
    Units.mapEquiv (placeReindex e).toMulEquiv x ∈ (σ (e d)).unitary ↔
      x ∈ (σ d).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff, AlgebraInvolution.mem_unitary_iff]
  change placeReindex e x.val * (σ (e d)) (placeReindex e x.val) = 1 ↔
    x.val * (σ d) x.val = 1
  rw [placeReindex_involution, ← map_mul]
  exact ⟨fun h => (placeReindex e).injective (h.trans (map_one (placeReindex e)).symm),
    fun h => (congrArg (placeReindex e) h).trans (map_one (placeReindex e))⟩

/-- Relabel the factors of the unitary group, including the distinguished factor. -/
def harrisUnitaryPlaceReindex (e : I ≃ J) :
    U[d] ≃ₜ* U[e d] where
  toFun g := ⟨Units.mapEquiv (placeReindex e).toMulEquiv g.val,
    (mem_unitary_placeReindex e g.val).2 g.property⟩
  invFun g := ⟨(Units.mapEquiv (placeReindex e).toMulEquiv).symm g.val,
    (mem_unitary_placeReindex e _).1 (by
      rw [MulEquiv.apply_symm_apply]
      exact g.property)⟩
  left_inv g := Subtype.ext ((Units.mapEquiv (placeReindex e).toMulEquiv).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((Units.mapEquiv (placeReindex e).toMulEquiv).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (Units.mapEquiv (placeReindex e).toMulEquiv) g.val h.val)
  continuous_toFun := by
    have hf : Continuous (placeReindex (n := n) e) :=
      continuous_pi fun j => continuous_apply (e.symm j)
    exact ((hf.units_map (placeReindex e).toMonoidHom).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hf : Continuous (placeReindex (n := n) e).symm :=
      continuous_pi fun i => by
        simpa [placeReindex, Equiv.piCongrLeft'] using
          (continuous_apply (e i) : Continuous fun x : J → B => x (e i))
    exact ((hf.units_map (placeReindex e).symm.toMonoidHom).comp
      continuous_subtype_val).subtype_mk _

@[simp]
theorem harrisUnitaryPlaceReindex_component (e : I ≃ J) (g : U[d]) (j : J) :
    (harrisUnitaryPlaceReindex e g).val.val j = g.val.val (e.symm j) :=
  rfl

theorem harrisUnitaryPlaceReindex_mem_compact_iff (e : I ≃ J) (g : U[d]) :
    harrisUnitaryPlaceReindex e g ∈ K[e d] ↔ g ∈ K[d] := by
  rw [mem_harrisUnitaryCompact_iff, mem_harrisUnitaryCompact_iff]
  constructor
  · intro h i
    simpa only [harrisUnitaryPlaceReindex_component, e.symm_apply_apply] using h (e i)
  · intro h j
    exact h (e.symm j)

/-- Relabel the factors of the maximal compact subgroup of the unitary group. -/
def harrisUnitaryCompactPlaceReindex (e : I ≃ J) : K[d] ≃ₜ* K[e d] where
  toFun k := ⟨harrisUnitaryPlaceReindex e k.val,
    (harrisUnitaryPlaceReindex_mem_compact_iff e k.val).2 k.property⟩
  invFun k := ⟨(harrisUnitaryPlaceReindex e).symm k.val,
    (harrisUnitaryPlaceReindex_mem_compact_iff e _).1 (by simpa only
      [ContinuousMulEquiv.apply_symm_apply] using k.property)⟩
  left_inv k := Subtype.ext ((harrisUnitaryPlaceReindex e).symm_apply_apply k.val)
  right_inv k := Subtype.ext ((harrisUnitaryPlaceReindex e).apply_symm_apply k.val)
  map_mul' g h := Subtype.ext (map_mul (harrisUnitaryPlaceReindex e) g.val h.val)
  continuous_toFun := ((harrisUnitaryPlaceReindex e).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((harrisUnitaryPlaceReindex e).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

/-- Relabel the matrices in the complexified Lie algebra of the unitary group. -/
def harrisUnitaryLiePlaceReindex (e : I ≃ J) :
    HarrisUnitaryLieAlgebra n I ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n J where
  toFun X := HarrisUnitaryLieAlgebra.mk (fun j => X.matrices (e.symm j))
  invFun X := HarrisUnitaryLieAlgebra.mk (fun i => X.matrices (e i))
  left_inv X := HarrisUnitaryLieAlgebra.ext (funext fun i => by simp)
  right_inv X := HarrisUnitaryLieAlgebra.ext (funext fun j => by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl

omit [DecidableEq I] [DecidableEq J] in
@[simp]
theorem harrisUnitaryLiePlaceReindex_matrices (e : I ≃ J)
    (X : HarrisUnitaryLieAlgebra n I) (j : J) :
    (harrisUnitaryLiePlaceReindex e X).matrices j = X.matrices (e.symm j) :=
  rfl

theorem harrisUnitaryLiePlaceReindex_mem_realForm_iff (e : I ≃ J)
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryLiePlaceReindex e X ∈ harrisUnitaryRealForm n J (e d) ↔
      X ∈ harrisUnitaryRealForm n I d := by
  change placeReindex e X.matrices + (σ (e d)) (placeReindex e X.matrices) = 0 ↔
    X.matrices + (σ d) X.matrices = 0
  rw [placeReindex_involution, ← map_add]
  exact ⟨fun h => (placeReindex e).injective (h.trans (map_zero (placeReindex e)).symm),
    fun h => (congrArg (placeReindex e) h).trans (map_zero (placeReindex e))⟩

omit [DecidableEq I] [DecidableEq J] in
theorem harrisUnitaryLiePlaceReindex_mem_compact_iff (e : I ≃ J)
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryLiePlaceReindex e X ∈ harrisUnitaryCompactLie n J (e d) ↔
      X ∈ harrisUnitaryCompactLie n I d := by
  let S := signatureMatrix n (n - 1)
  change X.matrices (e.symm (e d)) * S = S * X.matrices (e.symm (e d)) ↔
    X.matrices d * S = S * X.matrices d
  rw [e.symm_apply_apply]

theorem harrisUnitaryLiePlaceReindex_adjoint (e : I ≃ J) (g : U[d])
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryLiePlaceReindex e (HarrisUnitaryGroup.adjoint n I d g X) =
      HarrisUnitaryGroup.adjoint n J (e d) (harrisUnitaryPlaceReindex e g)
        (harrisUnitaryLiePlaceReindex e X) :=
  rfl

end Langlands.Shimura
