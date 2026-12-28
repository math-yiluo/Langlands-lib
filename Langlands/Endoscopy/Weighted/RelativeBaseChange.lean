import Langlands.Endoscopy.Weighted.RelativeBlock
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Torus.WeightBaseChangeComparison
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Extension of the relative determinant and geometric intertwiners -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted.RelativeBlock

universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K]

private theorem det_intertwine {V W : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (a : Module.End F V) (b : Module.End F W)
    (e : V ≃ₗ[F] W) (h : ∀ x, e (a x) = b (e x)) : a.det = b.det := by
  rw [← LinearMap.det_conj a e]
  congr 1
  exact LinearMap.ext fun x => (h (e.symm x)).trans (by rw [LinearEquiv.apply_symm_apply])

private theorem det_projection {V : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P Q : Submodule F V} (h : IsCompl P Q)
    (a : Module.End F V) (q : Module.End F Q) (hq : ∀ x : Q, (q x).val = a x.val) :
    (1 - a.comp (Q.projection P h.symm)).det = (1 - q).det := by
  let e := Submodule.prodEquivOfIsCompl P Q h
  have he : ∀ x, e ((LinearMap.id.prodMap (1 - q)) x) =
      (1 - a.comp (Q.projection P h.symm)) (e x) := by
    rintro ⟨u, v⟩
    change u.val + (v - q v).val = u.val + v.val - a (Q.projection P h.symm (u.val + v.val))
    rw [map_add, Submodule.projection_apply_left, Submodule.projection_apply_right,
      zero_add, Submodule.coe_sub, hq, add_sub_assoc]
  rw [← det_intertwine _ _ e he, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

private theorem det_scalarExtension {V W : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup W] [Module K W]
    (a : Module.End F V) (b : Module.End K W) (e : K ⊗[F] V ≃ₗ[K] W)
    (h : ∀ x, e (1 ⊗ₜ[F] a x) = b (e (1 ⊗ₜ[F] x))) : algebraMap F K a.det = b.det := by
  rw [← LinearMap.det_baseChange]
  apply det_intertwine _ _ e
  suffices e.toLinearMap.comp (a.baseChange K) = b.comp e.toLinearMap from LinearMap.ext_iff.mp this
  let := Module.compHom W (algebraMap F K)
  let := IsScalarTower.of_compHom F K W
  apply TensorProduct.AlgebraTensorModule.ext
  intro t x
  rw [show t ⊗ₜ[F] x = t • ((1 : K) ⊗ₜ[F] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  exact congrArg (t • ·) (h x)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {σ : G ≅ G}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000

/-- Identity on the zero weight space and `1 - dσ` on transverse vectors.
When `σ` fixes `i` both summands are invariant. -/
def displacement (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (σ : G ≅ G) :
    Module.End F (Additive (lieKernel G F)) :=
  1 - (Lie.targetMapLinear σ.hom F).comp
    ((transverse i).projection (weightSpace i 0) (complement hT i).symm)

theorem det_displacement (hT : IsSplitTorus T.toGrp) (hσ : i ≫ σ.hom = i) :
    (displacement hT i σ).det = delta hσ :=
  det_projection (F := F) (V := Additive (lieKernel G F)) (P := weightSpace i 0) (Q := transverse i)
    (complement hT i) (Lie.targetMapLinear σ.hom F) (action hσ).toLinearMap (action_apply hσ)

local notation "b" => algebraBaseMap F K
local notation "bc" => GroupScheme.baseChange b
local notation "T'" => Functor.obj (CommGroupScheme.baseChange b) T
local notation "G'" => Functor.obj (bc) G

local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom b)
  infer_instance

local instance : LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change LocallyOfFiniteType (pullback.snd G.X.hom b)
  infer_instance

private theorem displacement_weight (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    (σ : G ≅ G) {χ : characterLattice T} {x : Additive (lieKernel G F)}
    (hx : x ∈ weightSpace i χ) (h : χ ≠ 0) :
    displacement hT i σ x = x - Lie.targetMapLinear σ.hom F x := by
  have hx' : x ∈ transverse i := (le_biSup (fun ψ => weightSpace i ψ) h) hx
  rw [displacement, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
    Submodule.projection_apply_of_mem_left _ hx']

private theorem displacement_zero (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    (σ : G ≅ G) {x : Additive (lieKernel G F)} (hx : x ∈ weightSpace i 0) :
    displacement hT i σ x = x := by
  rw [displacement, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
    Submodule.projection_apply_of_mem_right _ hx, map_zero, sub_zero]

theorem displacement_extension (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (σ : G ≅ G)
    (x : Additive (lieKernel G F)) :
    Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] displacement hT i σ x) =
      displacement (T := T') (G := G') (hT.baseChange b) ((bc).map i) ((bc).mapIso σ)
        (Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] x)) := by
  classical
  have hx : x ∈ ⨆ χ, weightSpace i χ := by
    rw [(isInternal_weightSpace_of_isSplitTorus F G T hT i).submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx =>
    have hx' := weightSpace_baseChange_mem (K := K) G i χ hx
    by_cases h : χ = 0
    · subst χ
      rw [map_zero] at hx'
      rw [displacement_zero _ _ _ hx, displacement_zero _ _ _ hx']
    · have hn : characterLattice.baseChange b T χ ≠ 0 := by
        rw [← map_zero (characterLattice.baseChange b T)]
        exact (hT.characterLattice_baseChange_bijective b T).injective.ne h
      rw [displacement_weight _ _ _ hx h, displacement_weight _ _ _ hx' hn,
        TensorProduct.tmul_sub, map_sub, Lie.schemeScalarExtension_one_tmul,
        Lie.schemeScalarExtension_one_tmul]
      congr 1
      exact congrArg Additive.ofMul (Lie.kernelFieldExtension_target (K := K) σ.hom x.toMul)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

theorem delta_extension (hT : IsSplitTorus T.toGrp) (hσ : i ≫ σ.hom = i)
    (hσ' : (bc).map i ≫ ((bc).mapIso σ).hom = (bc).map i) :
    algebraMap F K (delta hσ) = delta (T := T') (G := G') hσ' := by
  rw [← det_displacement hT hσ, ← det_displacement (hT.baseChange b) hσ']
  exact det_scalarExtension (F := F) (K := K) (V := Additive (lieKernel G F))
    (W := Additive (lieKernel G' K)) _ _ (Lie.schemeScalarExtension (K := K) G)
    (displacement_extension hT i σ)

theorem delta_eq_of_geometric_intertwine (hT : IsSplitTorus T.toGrp) {τ : G ≅ G}
    (hσ : i ≫ σ.hom = i) (hτ : i ≫ τ.hom = i)
    (e : G' ≅ G') (he : (bc).map i ≫ e.hom = (bc).map i)
    (h : ((bc).mapIso σ).hom ≫ e.hom = e.hom ≫ ((bc).mapIso τ).hom) :
    delta hσ = delta hτ := by
  have hs : (bc).map i ≫ ((bc).mapIso σ).hom = (bc).map i := by
    rw [Functor.mapIso_hom, ← Functor.map_comp, hσ]
  have ht : (bc).map i ≫ ((bc).mapIso τ).hom = (bc).map i := by
    rw [Functor.mapIso_hom, ← Functor.map_comp, hτ]
  apply (algebraMap F K).injective
  rw [delta_extension hT hσ hs, delta_extension hT hτ ht]
  exact delta_eq_of_intertwine (T := T') (G := G') hs ht e he h

end Langlands.Endoscopy.Weighted.RelativeBlock
