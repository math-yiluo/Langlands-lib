import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Descent.GaloisSubgroupTransport
import Langlands.GroupScheme.Rational.TangentImage

/-! # Galois transport of the tangent submodule of a subgroup functor -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option maxHeartbeats 300000

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : K ≃ₐ[k] K)

local notation "RK" => CommRingCat.of K
local notation "A" => DualNumber K
local notation "Aσ" => GaloisTestAlgebra σ (DualNumber K)
local notation "b" => algebraBaseMap k K

private def dualNumberGaloisTestEquiv : A ≃ₐ[K] Aσ := by
  let f : A →ₐ[K] Aσ := {
    toRingHom := (GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of k) σ.toAlgHom).toRingHom
    commutes' t := by
      apply TrivSqZeroExt.ext
      · rfl
      · exact map_zero σ }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact TrivSqZeroExt.ext (σ.injective (congrArg TrivSqZeroExt.fst h))
      (σ.injective (congrArg TrivSqZeroExt.snd h))
  · intro x
    refine ⟨⟨σ.symm x.fst, σ.symm x.snd⟩, TrivSqZeroExt.ext ?_ ?_⟩
    · exact σ.apply_symm_apply _
    · exact σ.apply_symm_apply _

variable (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "V" => Additive (lieKernel GK K)

private local instance affineBaseChange : IsAffineHom (GK).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private theorem affineBaseChangeEquiv_galoisTangent (x : V) :
    affineBaseChangeEquiv k K G A ((baseChangeGaloisEquiv k K G σ x).toMul.val) =
      affineMap G (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) σ.toAlgHom)
        (affineBaseChangeEquiv k K G A x.toMul.val) := by
  let e := kernelBaseChangeLinearEquiv k K G K
  have h : e (baseChangeGaloisEquiv k K G σ x) = lieKernelMapLinear G σ.toAlgHom (e x) := by
    rw [baseChangeGaloisEquiv_apply]
    exact LinearEquiv.apply_symm_apply e _
  exact congrArg (fun y : Additive (lieKernel G K) => y.toMul.val) h

private theorem galoisTestPoint_galoisTangent (x : V) :
    galoisTestPoint k K σ A G (baseChangeGaloisEquiv k K G σ x).toMul.val =
      affineMap GK (dualNumberGaloisTestEquiv k K σ).toAlgHom x.toMul.val := by
  apply (affineBaseChangeEquiv k K G Aσ).injective
  rw [affineBaseChangeEquiv_galoisTestPoint, affineBaseChangeEquiv_naturality,
    affineBaseChangeEquiv_galoisTangent]
  rfl

/-- The canonical semilinear equivalence identifies the intrinsic tangent submodules
before and after transporting an all-test subgroup functor. -/
theorem mem_tangentSubmodule_galoisTransport (F : SubgroupFunctor GK) (x : V) :
    baseChangeGaloisEquiv k K G σ x ∈ RelativeRoot.tangentSubmodule
      (SubgroupFunctor.galoisTransport k K G σ F) ↔ x ∈ RelativeRoot.tangentSubmodule F := by
  rw [RelativeRoot.mem_tangentSubmodule, RelativeRoot.mem_tangentSubmodule]
  change _ ∈ (SubgroupFunctor.descentTransport b _ _ G F).carrier _ ↔ _
  rw [SubgroupFunctor.mem_descentTransport_iff_descentPoint]
  let T := (algSpec RK).obj (op (CommAlgCat.of RK A))
  let θ := galoisTestIso k K σ A
  let eCoeff := dualNumberGaloisTestEquiv k K σ
  have hp := galoisTestPoint_galoisTangent k K σ G x
  constructor
  · intro hx
    have h := F.comp_mem θ.inv hx
    change galoisTestPoint k K σ A G (baseChangeGaloisEquiv k K G σ x).toMul.val ∈ _ at h
    rw [hp] at h
    have h' := F.comp_mem ((algSpec RK).map (CommAlgCat.ofHom eCoeff.symm.toAlgHom).op) h
    change affineMap GK eCoeff.symm.toAlgHom (affineMap GK eCoeff.toAlgHom x.toMul.val) ∈ F.carrier T at h'
    have hcancel : eCoeff.symm.toAlgHom.comp eCoeff.toAlgHom = AlgHom.id K A :=
      AlgHom.ext eCoeff.symm_apply_apply
    rw [← affineMap_comp, hcancel, affineMap_id] at h'
    exact h'
  · intro hx
    have h := F.comp_mem ((algSpec RK).map (CommAlgCat.ofHom eCoeff.toAlgHom).op) hx
    change affineMap GK eCoeff.toAlgHom x.toMul.val ∈ _ at h
    rw [← hp] at h
    have h' := F.comp_mem θ.hom h
    change θ.hom ≫ (θ.inv ≫ _) ∈ _ at h'
    simpa only [Iso.hom_inv_id_assoc] using h'

/-- The canonical semilinear action also preserves the bracket. -/
theorem baseChangeGaloisEquiv_lie [LocallyOfFiniteType G.X.hom] (x y : V) :
    baseChangeGaloisEquiv k K G σ ⁅x, y⁆ =
      ⁅baseChangeGaloisEquiv k K G σ x, baseChangeGaloisEquiv k K G σ y⁆ := by
  let e := kernelBaseChangeLieEquiv k K G
  have he (z : V) : e (baseChangeGaloisEquiv k K G σ z) =
      lieKernelMapLinear G σ.toAlgHom (e z) := by
    change kernelBaseChangeLinearEquiv k K G K (baseChangeGaloisEquiv k K G σ z) = _
    rw [baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
    rfl
  apply e.injective
  change e (baseChangeGaloisEquiv k K G σ ⁅x, y⁆) =
    e ⁅baseChangeGaloisEquiv k K G σ x, baseChangeGaloisEquiv k K G σ y⁆
  rw [he, e.map_lie, e.map_lie, he, he, lieKernelMapLinear_lie]

/-- Compatibility of the actual subgroup functor and Lie-kernel constructions
with coefficient automorphisms. -/
def TangentGaloisTransportStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (σ : K ≃ₐ[k] K),
      let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
      ∀ (F : SubgroupFunctor H) (x : Additive (lieKernel H K)),
        baseChangeGaloisEquiv k K G σ x ∈ RelativeRoot.tangentSubmodule
          (SubgroupFunctor.galoisTransport k K G σ F) ↔ x ∈ RelativeRoot.tangentSubmodule F

theorem tangentGaloisTransport : TangentGaloisTransportStatement.{u} := by
  intro k K _ _ _ G _ σ
  dsimp only
  intro F x
  exact mem_tangentSubmodule_galoisTransport k K σ G F x

end Langlands.GroupScheme.Lie
