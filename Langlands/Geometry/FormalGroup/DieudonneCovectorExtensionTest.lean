import Langlands.Geometry.FormalGroup.DieudonneCovectorClosedField
import Langlands.Geometry.FormalGroup.PrimitivePerfectBaseChangeProof

/-! # Affine reconstruction on test algebras over a field extension -/

noncomputable section

open scoped TensorProduct

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates WittCovector

attribute [local instance] coordinateCharP comparisonAlgebra

variable (p : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [Field K] [CharP k p] [CharP K p]
    [PerfectRing k p] [PerfectRing K p] [Algebra k K] (T : FinitePGroupScheme p k)

local notation "W" => WittVector p k
local notation "W'" => WittVector p K
local notation "S" => FinitePGroupScheme.baseChange T K
local notation "A" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "A'" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G S))
local notation "M" => ofGroupScheme p k (FinitePGroupScheme.G T)
local notation "M'" => ofGroupScheme p K (FinitePGroupScheme.G S)
local notation "E" => primitiveBaseChangeEquiv p k K T

/-- The images of the original primitives generate after extending scalars. -/
theorem primitiveBaseChange_induction (P : M' → Prop)
    (h : ∀ x : M, P (E (1 ⊗ₜ[W] x)))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (a : W') x, P x → P (a • x)) (z : M') : P z := by
  obtain ⟨t,rfl⟩ := (E).surjective z
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add]; exact hadd _ _ hs ht
  | tmul a x =>
    have he : a ⊗ₜ[W] x = a • ((1 : W') ⊗ₜ[W] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul]
    exact hsmul _ _ (h x)

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra K B] [IsScalarTower k K B] [CharP B p]
  (g : ofGroupScheme p k T.G →ₗ[WittVector p k] Full p B)

private def extendAction : W' ⊗[W] ↥M →ₗ[W'] Full p B :=
  letI : IsScalarTower W W' (Full p B) := IsScalarTower.of_algebraMap_smul
    (fun a x => (full_smul_scalarTower p k K a x).symm)
  g.liftBaseChange W'

/-- Extend an action on primitive covectors to the pullback group, for a test
algebra which is already an algebra over the extension field. -/
def extensionTestMap : M' →ₗ[W'] Full p B :=
  (extendAction p k K T g).comp (E).symm.toLinearMap

theorem extensionTestMap_one (x : M) : extensionTestMap p k K T g (E (1 ⊗ₜ[W] x)) = g x := by
  rw [extensionTestMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change (1 : W') • g x = _
  exact one_smul W' _

local notation "g'" => extensionTestMap p k K T g

theorem extensionTestMap_frobenius
    (hf : ∀ x : M, g (frobenius p k A x) = Full.frobenius (k := k) (g x))
    (x : M') : g' (frobenius p K A' x) = Full.frobenius (k := K) (g' x) := by
  induction x using primitiveBaseChange_induction p k K T with
  | h x =>
    rw [← primitiveBaseChangeEquiv_frobenius, extensionTestMap_one, extensionTestMap_one, hf]
    rfl
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul a x hx => rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, hx]

theorem extensionTestMap_verschiebung
    (hv : ∀ x : M, g (verschiebung p k A x) = Full.verschiebung (k := k) (g x))
    (x : M') : g' (verschiebung p K A' x) = Full.verschiebung (k := K) (g' x) := by
  induction x using primitiveBaseChange_induction p k K T with
  | h x =>
    rw [← primitiveBaseChangeEquiv_verschiebung, extensionTestMap_one, extensionTestMap_one, hv]
    rfl
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul a x hx => rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, hx]

/-- Pull a point on the base changed group back to a point on the original group. -/
def restrictTestPoint : (A' →ₐ[K] B) ≃ (A →ₐ[k] B) :=
  let e := (primitiveCoordinateEquiv p k K T).toAlgEquiv
  let d : (A' →ₐ[K] B) ≃ (K ⊗[k] A →ₐ[K] B) :=
    { toFun := fun f => f.comp e.toAlgHom
      invFun := fun f => f.comp e.symm.toAlgHom
      left_inv := fun f => AlgHom.ext fun x => by simp
      right_inv := fun f => AlgHom.ext fun x => by simp }
  d.trans (Algebra.TensorProduct.liftEquivRight k K A B).symm

theorem restrictTestPoint_eval (f : A' →ₐ[K] B) (x : M) :
    Full.map f (E (1 ⊗ₜ[W] x)).val = Full.map (restrictTestPoint p k K T f) x.val := by
  apply Full.ext
  intro i
  rw [Full.map_coeff, Full.map_coeff, primitiveBaseChangeEquiv_one_tmul_coeff]
  rfl

theorem restrictTestPoint_iff (f : A' →ₐ[K] B) :
    (∀ x : M, Full.map (restrictTestPoint p k K T f) x.val = g x) ↔
      ∀ y : M', Full.map f y.val = g' y := by
  constructor
  · intro h y
    induction y using primitiveBaseChange_induction p k K T with
    | h x => rw [restrictTestPoint_eval, h, extensionTestMap_one]
    | hadd x y hx hy => rw [Submodule.coe_add, map_add, map_add, hx, hy]
    | hsmul a x hx => rw [Submodule.coe_smul_of_tower, map_smul, map_smul, hx]
  · intro h x
    rw [← restrictTestPoint_eval, h, extensionTestMap_one]

/-- Reconstruction over a perfect extension implies reconstruction for any test
algebra admitting a compatible action by the extension field. -/
theorem existsUnique_of_extensionTest (ht : HasAffinePointReconstruction p K S)
    (hf : ∀ x : M, g (frobenius p k A x) = Full.frobenius (k := k) (g x))
    (hv : ∀ x : M, g (verschiebung p k A x) = Full.verschiebung (k := k) (g x)) :
    ∃! a : A →ₐ[k] B, ∀ x : M, Full.map a x.val = g x := by
  obtain ⟨f,hf',hu⟩ := ht B g' (extensionTestMap_frobenius p k K T g hf)
    (extensionTestMap_verschiebung p k K T g hv)
  refine ⟨restrictTestPoint p k K T f, (restrictTestPoint_iff p k K T g f).mpr hf', ?_⟩
  intro a ha
  obtain ⟨b,rfl⟩ := (restrictTestPoint p k K T).surjective a
  exact congrArg (restrictTestPoint p k K T) (hu b ((restrictTestPoint_iff p k K T g b).mp ha))

end Langlands.DieudonneCovectors
