import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterLowering
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairedCharacterCoordinates

/-! # The matrix center projection on real parabolic evaluations -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N)
local notation "G" => GLProd ℂ (fun _ : Unit => N)
local notation "A" => GLProd ℂ (blockRanks B Unit)
local notation "R" => glReal N

/-- The ambient matrix Lie algebra in ordinary real block coordinates. -/
abbrev realOrdinaryLieProduct (N : ℕ) :=
  (realOrdinaryLieMatrix N).trans (Kostant.unitMatrixLieEquiv N).symm

local notation "e" => realOrdinaryLieProduct N
local notation "Z" => LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping e)

/-- Projection to the diagonal blocks in ordinary matrix coordinates. -/
def realInducedCenterProjection : (glReal N).envelopingCenter →ₐ[ℂ] Subalgebra.center ℂ
    (UniversalEnvelopingAlgebra ℂ A) :=
  (blockEnvelopingDecomposition B (ι := Unit)).centerProjection.comp (Z).toAlgHom

private theorem matrix_unit (i j : Fin N) :
    (e).symm (glBasis ℂ (fun _ : Unit => N) ⟨(),i,j⟩) =
      realBlockDirection (Matrix.single i j 1) := by
  apply (e).injective
  change (e) ((e).symm _) = (e) _
  rw [LieEquiv.apply_symm_apply,glBasis_apply]
  funext k
  cases k
  change (unit ℂ (fun _ : Unit => N) () i j) () = realOrdinaryLieMatrix N (realBlockDirection _)
  rw [unit,Pi.single_eq_same,realBlockDirection,realOrdinaryLieMatrix_tmul,one_smul]
  change Matrix.single i j (1 : ℂ) = (Matrix.single i j (1 : ℝ)).map Complex.ofReal
  ext k l
  simp [Matrix.single_apply]
  split <;> simp

private theorem upper_single {i j : Fin N} (h : blockIndex B i ≤ blockIndex B j) :
    (Matrix.single i j (1 : ℝ)).BlockTriangular B.coordinateBlock := by
  intro a b hab
  by_cases ha : i = a
  · subst a
    have hb : j ≠ b := fun he => (not_lt.mpr h) (he.symm ▸ hab)
    simp [hb]
  · simp [ha]

variable (X : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W) (f : X.Space →ₗ[ℂ] W)

local notation "d" => LieHom.comp (ModuleRep.lieAction X) (LieEquiv.toLieHom (LieEquiv.symm e))

private theorem projected_apply
    (hu : ∀ i j : Fin N, blockIndex B i < blockIndex B j → ∀ x,
      f (X.lieAction (realBlockDirection (Matrix.single i j 1)) x) = 0)
    (hl : ∀ a : Coord (blockRanks B Unit), ∀ x,
      f (X.lieAction (realBlockDirection (Matrix.single (blockCoord B a).2.1 (blockCoord B a).2.2 1)) x) =
        ρ (glBasis ℂ (blockRanks B Unit) a) (f x))
    (z : (R).envelopingCenter) (x : X.Space) :
    f (lift ℂ X.lieAction z.val x) = lift ℂ ρ (realInducedCenterProjection B z).val (f x) := by
  have hzero (u : UniversalEnvelopingAlgebra ℂ G) (h : u ∈ (blockEnvelopingDecomposition B (ι := Unit)).ideal) :
      f (lift ℂ d u x) = 0 := by
    rw [blockEnvelopingDecomposition_ideal] at h
    induction h using Submodule.span_induction with
    | mem u h =>
      obtain ⟨⟨⟨⟩,i,j⟩,ha,v,rfl⟩ := h
      rw [map_mul,Module.End.mul_apply,lift_ι_apply]
      change f (X.lieAction ((e).symm _) _) = 0
      rw [matrix_unit]
      exact hu i j ((blockAdjointWeight_pos_iff B ⟨(),i,j⟩).mp ha) _
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,add_zero]
    | smul a b _ hb => simp only [map_smul,LinearMap.smul_apply,hb,smul_zero]
  have he := hzero _ ((blockEnvelopingDecomposition B (ι := Unit)).sub_centerProjection_mem (Z z))
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at he
  have hz : lift ℂ d (Z z).val = lift ℂ X.lieAction z.val := by
    rw [lift_comp_apply]
    exact congrArg (lift ℂ X.lieAction) ((LieEnvelopingEquiv.enveloping e).symm_apply_apply z.val)
  rw [hz] at he
  refine he.trans ?_
  let l := (blockMatrixInclusion B (ι := Unit)).toLieHom
  have hLie (Y : A) (v : X.Space) : f (((d).comp l) Y v) = ρ Y (f v) := by
    let g := f.comp ((LinearMap.applyₗ («R» := ℂ) v).comp ((d).comp l).toLinearMap)
    let h := (LinearMap.applyₗ («R» := ℂ) (f v)).comp ρ.toLinearMap
    suffices g = h from LinearMap.congr_fun this Y
    apply (glBasis ℂ (blockRanks B Unit)).ext
    intro a
    change f (X.lieAction ((e).symm (blockMatrixInclusion B (glBasis ℂ (blockRanks B Unit) a))) v) = _
    rw [blockMatrixInclusion_basis]
    obtain ⟨⟨⟨⟩,j⟩,p,q⟩ := a
    rw [show blockCoord B (ι := Unit) ⟨((),j),p,q⟩ = ⟨(), B.index j p, B.index j q⟩ from rfl, matrix_unit]
    exact hl ⟨((),j),p,q⟩ v
  have h := lift_apply_map_of_intertwines ((d).comp l) ρ f hLie (realInducedCenterProjection B z).val x
  rw [lift_comp_apply] at h
  exact h

open Langlands.Automorphic

/-- A linear realization of a coefficient layer on which the projected
center kills the image gives central lowering of parabolic evaluations. -/
def RealInducedCenterProjectionStatement : Prop :=
  ∀ {N : ℕ} (B : BlockShape N) (π : Blocks ℝ B) (s : Fin B.length → ℂ)
    (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
    (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
    (S T : Submodule ℂ (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space))
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (p : (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) →ₗ[ℂ] W),
    (∀ y ∈ S, p y = 0 → y ∈ T) →
    (∀ i j : Fin N, blockIndex B i < blockIndex B j → ∀ y ∈ S,
      p (realTensorCoefficientDerivative π s F (Matrix.single i j 1) y) = 0) →
    (∀ a : Coord (blockRanks B Unit), ∀ y ∈ S,
      p (realTensorCoefficientDerivative π s F
        (Matrix.single (blockCoord B a).2.1 (blockCoord B a).2.2 1) y) =
        ρ (glBasis ℂ (blockRanks B Unit) a) (p y)) →
    (∃ z : (glReal N).envelopingCenter, χ z = 1 ∧ ∀ y ∈ S,
      lift ℂ ρ (realInducedCenterProjection B z).val (p y) = 0) →
    RealInducedCenterLowers π s F χ S T

#check RealInducedCenterProjectionStatement

theorem realInducedCenterProjection_lower : RealInducedCenterProjectionStatement := by
  intro N B π s F χ S T W _ _ ρ p hp hu hl hz
  obtain ⟨z,hz,hkill⟩ := hz
  refine ⟨z,hz,?_⟩
  intro X f hf hS x
  apply hp _ (hS _)
  refine (projected_apply B X ρ (p.comp f) ?_ ?_ z x).trans (hkill _ (hS x))
  · intro i j hij v
    rw [LinearMap.comp_apply,hf _ (upper_single B hij.le)]
    exact hu i j hij _ (hS v)
  · rintro ⟨⟨⟨⟩,j⟩,a,b⟩ v
    have hj : blockIndex B (B.index j a) ≤ blockIndex B (B.index j b) := by simp
    change p (f (X.lieAction (realBlockDirection (Matrix.single (B.index j a) (B.index j b) 1)) v)) = _
    rw [hf _ (upper_single B hj)]
    exact hl ⟨((),j),a,b⟩ _ (hS v)

end Langlands.NormalizedIntertwining.Archimedean
