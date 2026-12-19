import Langlands.Global.HermitianDiagonalBaseChange

/-! # Unitary groups as plane vector stabilizers under scalar extension -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Langlands.Shimura Matrix
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel

variable {ι : Type}

/-- Put the same scalar in every tensor coordinate of the extended frame. -/
def extendedFrameTensor {k D S : Type} [CommRing k] [Ring D] [Algebra k D]
    [CommRing S] [Algebra k S] (s : S) (x : (ι → D) × D × D) :
    (ι → S ⊗[k] D) × (S ⊗[k] D) × (S ⊗[k] D) :=
  (fun i => s ⊗ₜ[k] x.1 i, s ⊗ₜ[k] x.2.1, s ⊗ₜ[k] x.2.2)

namespace IsDiagonalChart
variable [Fintype ι] [DecidableEq ι] {B D : Type} [Ring B] [Ring D]
section General
variable {R : Type} [CommRing R] [Algebra R B] [Algebra R D]
  {τ : AlgebraInvolution R B} {θ : AlgebraInvolution R D}
  {e : B ≃ₐ[R] Matrix (Option ι) (Option ι) D} {d : Option ι → D}
  (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)

private theorem optionChart : IsDiagonalChart τ θ e
    (fun i : Option ι => i.elim ((h.units none).unit : D) (d ∘ some)) := by
  have hd : (fun i : Option ι => i.elim ((h.units none).unit : D) (d ∘ some)) = d := by
    funext i
    cases i <;> rfl
  rw [hd]
  exact h

/-- Coordinates identifying the enlarged diagonal space plus one line
with a fixed hyperbolic extension of the other coefficients. -/
def planeCoordinates (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none) :
    ((Option ι → D) × D) ≃ₗ[R] ((ι → D) × D × D) :=
  planeDecomposition θ (h.units none).unit b hb

/-- Send a unitary element to the isometry fixing the vector of level `-d none`. -/
def planeEquiv (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none) :
    τ.unitary ≃* planeVectorStabilizer θ (d ∘ some) b :=
  h.optionChart.isometryEquiv.trans (planeStabilizerEquiv θ (d ∘ some)
    (h.units none).unit b hb (fun i => h.units (some i)))

theorem planeEquiv_apply (g : τ.unitary) (x : (Option ι → D) × D) :
    (h.planeEquiv b hb g).val.val (h.planeCoordinates b hb x) =
      h.planeCoordinates b hb (e g.val.val *ᵥ x.1,x.2) :=
  planeExtension_apply θ (d ∘ some) (h.units none).unit b hb (h.optionChart.isometryEquiv g) x

theorem planeCoordinates_vector :
    h.planeCoordinates b hb (0,1) = planeLevelVector θ b :=
  planeDecomposition_vector θ (h.units none).unit b hb

include h hb in
theorem planeLevelVector_level :
    extendedFramePair θ (d ∘ some) (planeLevelVector θ b) (planeLevelVector θ b) =
      -d none :=
  extendedFramePair_self_vector θ (h.units none).unit b hb (d ∘ some)
end General

section Rational
variable [Algebra ℚ B] [Algebra ℚ D]
  {τ : AlgebraInvolution ℚ B} {θ : AlgebraInvolution ℚ D}
  {e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D}
  (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)
  (S : Type) [CommRing S] [Algebra ℚ S]

include hb in
theorem planeTrace_baseChange :
    (1 : S) ⊗ₜ[ℚ] b + θ.baseChange S ((1 : S) ⊗ₜ[ℚ] b) = (1 : S) ⊗ₜ[ℚ] d none := by
  rw [AlgebraInvolution.baseChange_tmul, ← TensorProduct.tmul_add, hb]

local notation "bS" => ((1 : S) ⊗ₜ[ℚ] b)
local notation "hbS" => planeTrace_baseChange b hb S

theorem planeCoordinates_tensor (s : S) (x : (Option ι → D) × D) :
    extendedFrameTensor (k := ℚ) s (h.planeCoordinates b hb x) =
      (h.baseChange S).planeCoordinates bS hbS (fun i => s ⊗ₜ[ℚ] x.1 i, s ⊗ₜ[ℚ] x.2) := by
  simp only [extendedFrameTensor, planeCoordinates, planeDecomposition, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, AlgebraInvolution.baseChange_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.tmul_sub, TensorProduct.tmul_add]

/-- The scalar-extended isometry associated to a rational unitary element
acts on pure tensors by the original stabilizer action. -/
theorem planeEquiv_extendUnitary (g : τ.unitary) (s : S) (x : (ι → D) × D × D) :
    ((h.baseChange S).planeEquiv bS hbS (extendUnitary τ S g)).val.val
      (extendedFrameTensor (k := ℚ) s x) =
    extendedFrameTensor (k := ℚ) s ((h.planeEquiv b hb g).val.val x) := by
  obtain ⟨y,rfl⟩ := (h.planeCoordinates b hb).surjective x
  rw [planeEquiv_apply, planeCoordinates_tensor, planeCoordinates_tensor, planeEquiv_apply]
  exact congrArg (fun v => (h.baseChange S).planeCoordinates bS hbS (v, s ⊗ₜ[ℚ] y.2))
    (h.isometryEquiv_extendUnitary S g s y.1)
end Rational
end IsDiagonalChart
end Langlands.Global.WeilSiegel
