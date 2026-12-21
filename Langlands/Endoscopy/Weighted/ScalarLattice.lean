import Langlands.Endoscopy.Weighted.LocalModelPrimitive
import Langlands.GroupScheme.IntegralModel.LieLatticeBaseChange
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange

/-! # Generators for Lie lattices under extension of local fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : IntegralModel ↥𝒪[F] F G)
  (K : Type u) [Field K] [Algebra F K]

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (Spec.algebraMap F K)) G

/-- Extend a rational Lie vector to a rational vector of the pullback group. -/
def rationalExtension (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (x : RationalLie.Space G) : RationalLie.Space ((GroupScheme.baseChange (Spec.algebraMap F K)).obj G) :=
  (Lie.kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x)

omit [ValuativeRel F] in
/-- Evaluation of the extended vector in a further extension recovers direct
coefficient change on the original group. -/
theorem rationalExtension_coefficients (L : Type u) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (x : RationalLie.Space G) :
    Lie.kernelBaseChangeLinearEquiv F K G L (lieKernelMapLinear (GK) (Algebra.ofId K L)
      (rationalExtension K G x)) = lieKernelMapLinear G (Algebra.ofId F L) x := by
  rw [Lie.kernelBaseChangeLinearEquiv_naturality, rationalExtension,
    LinearEquiv.apply_symm_apply, Lie.lieKernelMapLinear_base]

variable [ValuativeRel K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]

local instance modelAffine : IsAffineHom
    ((GroupScheme.baseChange (algebraBaseMap ↥𝒪[F] ↥𝒪[K])).obj B.group).X.hom := by
  change IsAffineHom (Limits.pullback.snd B.group.X.hom (algebraBaseMap ↥𝒪[F] ↥𝒪[K]))
  infer_instance

/-- The rational lattice maps into the lattice of the extended model. -/
theorem rationalExtension_mem {x : RationalLie.Space G} (hx : x ∈ RationalLie.lattice B) :
    rationalExtension K G x ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K) := by
  have h := B.baseChange_mem_lieLattice (A := ↥𝒪[K]) (B := K)
    (Y := (GenericLie.equiv ↥𝒪[F] G).symm x) hx
  rw [GenericLie.baseChange_apply, LinearEquiv.apply_symm_apply] at h
  exact h

/-- Every integral tangent vector of the base change is a finite sum of
integral multiples of the images of integral tangent vectors. -/
theorem induction_baseChange (hB : B.IsSmooth) (p : RationalLie.Space (GK) → Prop)
    (add : ∀ x y, p x → p y → p (x + y))
    (scale : ∀ (a : ↥𝒪[K]) (x : RationalLie.Space G), x ∈ RationalLie.lattice B →
      p ((a : K) • rationalExtension K G x))
    (y : RationalLie.Space (GK)) (hy : y ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K)) : p y := by
  let : Smooth B.group.X.hom := hB
  let e := (Lie.smoothKernelScalarExtension B.group ↥𝒪[K]).trans
    (Lie.kernelBaseChangeLinearEquiv ↥𝒪[F] ↥𝒪[K] B.group ↥𝒪[K]).symm
  let d := GenericLie.equiv ↥𝒪[K] (GK)
  obtain ⟨z, hz⟩ := ((B.baseChange ↥𝒪[K] K).mem_lieLattice (d.symm y)).mp hy
  obtain ⟨u, rfl⟩ := e.surjective z
  rw [← d.apply_symm_apply y, ← hz]
  clear hz
  induction u using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, map_add, map_add]
    exact add _ _ hv hw
  | tmul a X =>
    have he : e (a ⊗ₜ[↥𝒪[F]] X) = a • B.lieModuleBaseChange (A := ↥𝒪[K]) (B := K) X := by
      unfold e
      rw [LinearEquiv.trans_apply, Lie.smoothKernelScalarExtension_tmul,
        map_smul]
      rfl
    rw [he, map_smul, GenericLie.smul_def, map_smul, B.lieMap_baseChange,
      GenericLie.baseChange_apply, LinearEquiv.apply_symm_apply]
    apply scale a ((GenericLie.equiv ↥𝒪[F] G) (B.lieMap X))
    exact ⟨X, rfl⟩

end Langlands.Endoscopy.Weighted.LocalModel
