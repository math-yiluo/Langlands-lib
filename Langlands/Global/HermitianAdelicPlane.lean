import Langlands.Global.HermitianPlaneHomeomorphism

/-! # Adelic plane stabilizers and their rational points -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Langlands.Shimura Topology
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
local notation "Af" => FiniteAdeles ℚ

section Extension
variable {S : Type} [CommRing S] [Algebra ℚ S]
local notation "DS" => S ⊗[ℚ] D
local notation "V" => ((ι → DS) × DS × DS)

/-- Extended frame tensors determine a linear map on the extended space. -/
theorem extendedFrameTensor_ext {Y : Type} [AddCommGroup Y] [Module S Y]
    [Module ℚ Y] [IsScalarTower ℚ S Y]
    {f g : V →ₗ[S] Y} (h : ∀ (s : S) (x : (ι → D) × D × D),
      f (extendedFrameTensor (k := ℚ) s x) = g (extendedFrameTensor (k := ℚ) s x)) : f = g := by
  classical
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    have he : extendedFrameTensor (k := ℚ) s (Pi.single i x,0,0) =
        (Pi.single i (s ⊗ₜ[ℚ] x),0,0) := by
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i <;> simp [extendedFrameTensor, Pi.single_apply, hj]
      · simp [extendedFrameTensor]
    have ha := h s (Pi.single i x,0,0)
    rw [he] at ha
    exact ha
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro s x
      change f (fun _ => 0,s ⊗ₜ[ℚ] x,0) = g (fun _ => 0,s ⊗ₜ[ℚ] x,0)
      simpa [extendedFrameTensor] using h s (0,x,0)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro s x
      change f (fun _ => 0,0,s ⊗ₜ[ℚ] x) = g (fun _ => 0,0,s ⊗ₜ[ℚ] x)
      simpa [extendedFrameTensor] using h s (0,0,x)
end Extension

variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : D)

/-- The stabilizer after extension to a commutative rational algebra. -/
abbrev extendedPlaneStabilizer (S : Type) [CommRing S] [Algebra ℚ S] :=
  planeVectorStabilizer (θ.baseChange S) (fun i => (1 : S) ⊗ₜ[ℚ] c i) ((1 : S) ⊗ₜ[ℚ] b)

/-- Real and finite adelic isometries fixing the given plane vector. -/
abbrev adelicPlaneStabilizer :=
  extendedPlaneStabilizer θ c b ℝ × extendedPlaneStabilizer θ c b Af

variable {θ c b}

/-- Compatibility of the extended action with a specified rational action. -/
def IsPlaneExtension {S : Type} [CommRing S] [Algebra ℚ S]
    (x : planeVectorStabilizer θ c b) (y : extendedPlaneStabilizer θ c b S) : Prop :=
  ∀ (s : S) (v : (ι → D) × D × D), y.val.val (extendedFrameTensor (k := ℚ) s v) =
    extendedFrameTensor (k := ℚ) s (x.val.val v)

namespace IsPlaneExtension
variable {S : Type} [CommRing S] [Algebra ℚ S]
  {x x' : planeVectorStabilizer θ c b} {y y' : extendedPlaneStabilizer θ c b S}

theorem unique (h : IsPlaneExtension x y) (h' : IsPlaneExtension x y') : y = y' := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact extendedFrameTensor_ext fun s v => (h s v).trans (h' s v).symm

theorem mul (h : IsPlaneExtension x y) (h' : IsPlaneExtension x' y') :
    IsPlaneExtension (x * x') (y * y') := by
  intro s v
  exact (congrArg y.val.val (h' s v)).trans (h s (x'.val.val v))

theorem inv (h : IsPlaneExtension x y) : IsPlaneExtension x⁻¹ y⁻¹ := by
  intro s v
  exact y.val.val.symm_apply_eq.mpr (by simpa using (h s (x.val.val.symm v)).symm)
end IsPlaneExtension

/-- Pairs coming from the same rational isometry of the extended frame fixing the vector. -/
def planeDiagonal (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : D) :
    Subgroup (adelicPlaneStabilizer θ c b) where
  carrier := {g | ∃ x : planeVectorStabilizer θ c b,
    IsPlaneExtension x g.1 ∧ IsPlaneExtension x g.2}
  one_mem' := ⟨1,fun _ _ => rfl,fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨x*y,hx.mul hy,hx'.mul hy'⟩
  inv_mem' := by
    rintro _ ⟨x,hx,hx'⟩
    exact ⟨x⁻¹,hx.inv,hx'.inv⟩

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- The unitary group in the real and finite factors. -/
abbrev adelicUnitary (τ : AlgebraInvolution ℚ B) :=
  (τ.baseChange ℝ).unitary × (τ.baseChange Af).unitary

/-- The rational unitary diagonal. -/
def unitaryDiagonal (τ : AlgebraInvolution ℚ B) : τ.unitary →* adelicUnitary τ :=
  (extendUnitary τ ℝ).prod (extendUnitary τ Af)

namespace IsDiagonalChart
variable [Module.Finite ℚ B] [Module.Finite ℚ D] [DecidableEq ι]
  {τ : AlgebraInvolution ℚ B} {e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D}
  {d : Option ι → D}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

/-- The diagonal chart simultaneously at infinity and the finite adeles. -/
def adelicPlaneEquiv (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none) :
    adelicUnitary τ ≃ₜ* adelicPlaneStabilizer θ (d ∘ some) b := by
  let r := (h.baseChange ℝ).planeHomeomorphism ((1 : ℝ) ⊗ₜ[ℚ] b) (planeTrace_baseChange b hb ℝ)
  let f := (h.baseChange Af).planeHomeomorphism ((1 : Af) ⊗ₜ[ℚ] b) (planeTrace_baseChange b hb Af)
  exact ⟨r.toMulEquiv.prodCongr f.toMulEquiv, r.continuous.prodMap f.continuous,
    r.symm.continuous.prodMap f.symm.continuous⟩

/-- The chart identifies the rational unitary diagonal with the intrinsically defined
rational subgroup in the adelic stabilizer. -/
theorem map_unitaryDiagonal_adelicPlaneEquiv (h : IsDiagonalChart τ θ e d)
    (b : D) (hb : b + θ b = d none) :
    (unitaryDiagonal τ).range.map (h.adelicPlaneEquiv b hb).toMulEquiv.toMonoidHom =
      planeDiagonal θ (d ∘ some) b := by
  ext g
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨h.planeEquiv b hb x,h.planeEquiv_extendUnitary b hb ℝ x,
      h.planeEquiv_extendUnitary b hb Af x⟩
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨y,rfl⟩ := (h.planeEquiv b hb).surjective x
    exact ⟨_,⟨y,rfl⟩,Prod.ext (hx.unique (h.planeEquiv_extendUnitary b hb ℝ y)).symm
      (hx'.unique (h.planeEquiv_extendUnitary b hb Af y)).symm⟩

end IsDiagonalChart
end Langlands.Global.WeilSiegel
