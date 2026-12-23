import Langlands.Endoscopy.Weighted.ScalarLattice
import Langlands.GroupScheme.Lie.SmoothScalarExtension

/-!
# The geometric Lie lattice as the Lie lattice of an extended model

For a smooth integral model `B` over `𝒪[F]` and a domain `O` with fraction field the separable
closure `K`, whose image in `K` is exactly the set of elements of nonnegative valuation, the
geometric lattice of `B` corresponds to the Lie lattice of the model `B.baseChange O K`.
-/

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "vK" => LocalField.algebraicExtensionAddValuation F K

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : IntegralModel ↥𝒪[F] F G)

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (Spec.algebraMap F K)) G

local instance extendedAffine : IsAffineHom (GK).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (Spec.algebraMap F K))
  infer_instance

theorem zero_mem_geometricLattice : (0 : Additive (lieKernel G K)) ∈ geometricLattice B :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem add_mem_geometricLattice {x y : Additive (lieKernel G K)}
    (hx : x ∈ geometricLattice B) (hy : y ∈ geometricLattice B) :
    x + y ∈ geometricLattice B := by
  obtain ⟨n, u, a, hu, ha, rfl⟩ := hx
  obtain ⟨m, v, b, hv, hb, rfl⟩ := hy
  refine ⟨n + m, Fin.append u v, Fin.append a b, fun i => ?_, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hu i
    | right i => simpa only [Fin.append_right] using hv i
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using ha i
    | right i => simpa only [Fin.append_right] using hb i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem smul_extend_mem_geometricLattice {a : K} (ha : 0 ≤ vK a) {y : RationalLie.Space G}
    (hy : y ∈ RationalLie.lattice B) :
    a • (GeometricLie.extend K G y).val ∈ geometricLattice B :=
  ⟨1, fun _ => y, fun _ => a, fun _ => hy, fun _ => ha, by simp⟩

variable (O : Type u) [CommRing O] [IsDomain O] [Algebra O (SeparableClosure F)]
  [IsFractionRing O (SeparableClosure F)] [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] (SeparableClosure F)]
  [IsScalarTower ↥𝒪[F] O (SeparableClosure F)] [IsScalarTower ↥𝒪[F] F (SeparableClosure F)]

/-- The Lie algebra of `G` over `K`, viewed as the generic Lie algebra of the base change of
`G` to `K`, with its `O`-module structure. -/
def extendedLie : Additive (lieKernel G K) ≃ₗ[K] GenericLie O (GK) :=
  (Lie.kernelBaseChangeLinearEquiv F K G K).symm.trans (GenericLie.equiv O (GK)).symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsDomain O]
  [IsFractionRing O (SeparableClosure F)] in
theorem extendedLie_extend (y : RationalLie.Space G) :
    extendedLie O (GeometricLie.extend K G y).val =
      GenericLie.baseChange ↥𝒪[F] O G ((GenericLie.equiv ↥𝒪[F] G).symm y) := rfl

/-- The scalar multiple of the extension of an integral tangent vector lies in the geometric
lattice. -/
theorem extendedLie_symm_smul_mem (hO : ∀ z : K, 0 ≤ vK z ↔ ∃ o : O, algebraMap O K o = z)
    (a : O) (X : B.LieModule) :
    (extendedLie O).symm ((B.baseChange O K).lieMap
      (a • B.lieModuleBaseChange (A := O) (B := K) X)) ∈ geometricLattice B := by
  have hy : (GenericLie.equiv ↥𝒪[F] G) (B.lieMap X) ∈ RationalLie.lattice B := by
    change (GenericLie.equiv ↥𝒪[F] G).symm ((GenericLie.equiv ↥𝒪[F] G) (B.lieMap X)) ∈
      B.lieLattice
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨X, rfl⟩
  have hb : (extendedLie O).symm (GenericLie.baseChange ↥𝒪[F] O G (B.lieMap X)) =
      (GeometricLie.extend K G ((GenericLie.equiv ↥𝒪[F] G) (B.lieMap X))).val := by
    rw [LinearEquiv.symm_apply_eq, extendedLie_extend, LinearEquiv.symm_apply_apply]
  rw [LinearMap.map_smul, B.lieMap_baseChange, GenericLie.smul_def, LinearEquiv.map_smul, hb]
  exact smul_extend_mem_geometricLattice B ((hO _).mpr ⟨a, rfl⟩) hy

/-- **The geometric lattice is the extended model lattice.** -/
theorem mem_geometricLattice_iff_baseChange (hB : B.IsSmooth)
    (hO : ∀ z : K, 0 ≤ vK z ↔ ∃ o : O, algebraMap O K o = z) (x : Additive (lieKernel G K)) :
    x ∈ geometricLattice B ↔ extendedLie O x ∈ (B.baseChange O K).lieLattice := by
  constructor
  · rintro ⟨n, y, a, hy, ha, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨o, ho⟩ := (hO (a i)).mp (ha i)
    rw [map_smul, ← ho, ← GenericLie.smul_def]
    refine Submodule.smul_mem _ o ?_
    rw [extendedLie_extend]
    exact B.baseChange_mem_lieLattice (hy i)
  · intro hx
    let : Smooth B.group.X.hom := hB
    let e := (Lie.smoothKernelScalarExtension B.group O).trans
      (Lie.kernelBaseChangeLinearEquiv ↥𝒪[F] O B.group O).symm
    obtain ⟨z, hz⟩ := ((B.baseChange O K).mem_lieLattice _).mp hx
    obtain ⟨u, rfl⟩ := e.surjective z
    have hxu : x = (extendedLie O).symm ((B.baseChange O K).lieMap (e u)) := by
      rw [hz, LinearEquiv.symm_apply_apply]
    rw [hxu]
    clear hz hxu hx
    induction u using TensorProduct.inductionOn with
    | add v w hv hw =>
      rw [map_add, map_add, map_add]
      exact add_mem_geometricLattice B hv hw
    | tmul a X =>
      have he : e (a ⊗ₜ[↥𝒪[F]] X) = a • B.lieModuleBaseChange (A := O) (B := K) X := by
        unfold e
        rw [LinearEquiv.trans_apply, Lie.smoothKernelScalarExtension_tmul, map_smul]
        rfl
      rw [he]
      exact extendedLie_symm_smul_mem B O hO a X

end Langlands.Endoscopy.Weighted.LocalModel
