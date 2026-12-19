import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieCenter
import Langlands.GroupScheme.Lie.SemisimpleNilpotentMatrix
import Langlands.GroupScheme.Lie.AffineBracketMatrix
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.SmoothScalarExtension
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.IntegralModel.IntegralDiagonalRepresentation
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # Tangent matrices over the base ring and its field fibres -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie ValuativeRel TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

section Fibre

variable {R : Type u} [CommRing R] {H : GroupScheme (Spec (CommRingCat.of R))}
  [IsAffineHom H.X.hom] {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
  (K : Type u) [Field K] [Algebra R K]

local notation "Hₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap R K)) H

private local instance : IsAffineHom (Hₖ).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap R K))
  infer_instance

private local instance modelLieRing : LieRing (Additive (lieKernel H (CommRingCat.of R))) :=
  instAffineKernelLieRing (R := CommRingCat.of R) H (A := CommRingCat.of R)

private local instance modelCoeffLieRing : LieRing (Additive (lieKernel H K)) :=
  instAffineKernelLieRing (R := CommRingCat.of R) H (A := K)

private local instance modelCoeffLieAlgebra : LieAlgebra K (Additive (lieKernel H K)) :=
  instAffineKernelLieAlgebra (R := CommRingCat.of R) H (A := K)

/-- The field-fibre comparison respects the bracket, as tested in a monomorphic
representation over the base ring. -/
theorem fibre_bracket (hρ : Mono ρ.hom.hom) (x y : Additive (lieKernel Hₖ K)) :
    kernelBaseChangeLinearEquiv R K H K ⁅x, y⁆ =
      ⁅kernelBaseChangeLinearEquiv R K H K x, kernelBaseChangeLinearEquiv R K H K y⁆ := by
  let σ := ρ.baseChange (algebraBaseMap R K)
  have hσ (z : Additive (lieKernel Hₖ K)) :
      ρ.kernelDifferential K (kernelBaseChangeLinearEquiv R K H K z) =
        σ.kernelDifferential K z := (ρ.tangentMatrix_baseChange K z.toMul).symm
  have hi : Function.Injective (ρ.kernelDifferential K) := fun _ _ h =>
    Additive.toMul.injective (ρ.tangentMatrix_injective hρ K h)
  apply hi
  rw [hσ, MatrixRepresentation.kernelDifferential_commutator,
    MatrixRepresentation.kernelDifferential_commutator, hσ, hσ]

/-- If a tangent reduces to a central element acting nilpotently in a faithful
representation over an algebraically closed field fibre, its matrix reduces to zero. -/
theorem fibre_zero [IsAlgClosed K] (h₂ : (2 : K) ≠ 0) (hH : IsReductive H)
    (hρ : Mono ρ.hom.hom) (x : Additive (lieKernel H (CommRingCat.of R)))
    (hc : ∀ y : Additive (lieKernel H (CommRingCat.of R)),
      lieKernelMapLinear H (Algebra.ofId R K) ⁅x, y⁆ = 0)
    (hn : IsNilpotent ((algebraMap R K).mapMatrix (ρ.kernelDifferential (CommRingCat.of R) x))) :
    (algebraMap R K).mapMatrix (ρ.kernelDifferential (CommRingCat.of R) x) = 0 := by
  have := hH.smooth
  let e := kernelBaseChangeLinearEquiv R K H K
  let v := lieKernelMapLinear H (Algebra.ofId R K) x
  have hz (z : Additive (lieKernel Hₖ K)) : ⁅z, e.symm v⁆ = 0 := by
    rw [← lie_skew, neg_eq_zero]
    apply e.injective
    rw [LinearEquiv.map_zero, fibre_bracket ρ K hρ, LinearEquiv.apply_symm_apply]
    obtain ⟨t, ht⟩ := (smoothKernelScalarExtension H K).surjective (e z)
    rw [← ht]
    clear ht
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, lie_add, ha, hb, zero_add]
    | tmul a y =>
      rw [smoothKernelScalarExtension_tmul, lie_smul, ← lieKernelMapLinear_lie, hc, smul_zero]
  have hs := semisimple_of_central h₂ (hH.isConnectedReductive_baseChange (algebraBaseMap R K))
    (e.symm v) hz n (ρ.baseChange (algebraBaseMap R K))
  have he : (ρ.baseChange (algebraBaseMap R K)).tangentMatrix K (e.symm v).toMul =
      (algebraMap R K).mapMatrix (ρ.kernelDifferential (CommRingCat.of R) x) := by
    rw [MatrixRepresentation.tangentMatrix_baseChange]
    change ρ.tangentMatrix K (e (e.symm v)).toMul = _
    rw [LinearEquiv.apply_symm_apply]
    exact ρ.tangentMatrix_naturality (Algebra.ofId R K) x.toMul
  rw [he] at hs
  exact hs.eq_zero_of_isNilpotent hn

end Fibre

section Model

open GroupScheme.AffineLinearEmbedding

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G)

theorem exists_faithful (hM : IsReductive M.group) :
    ∃ (n : ℕ) (ρ : MatrixRepresentation M.group (Fin n)), Mono ρ.hom.hom := by
  have hG : IsConnectedReductive G :=
    (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  obtain ⟨n, A, ha, hb, hc⟩ := M.exists_integral_matrixCoefficients hG
  refine ⟨n, modelRep M.group M.coordIso A ha hb, ?_⟩
  have hm : Mono (toGLHom M.coordCorep A ha hb).hom.hom :=
    (isClosedSubgroup_toGLHom M.coordCorep A ha hb hc).mono_overHom
  change Mono ((modelIso M.group M.coordIso).inv.hom.hom ≫ (toGLHom M.coordCorep A ha hb).hom.hom)
  infer_instance

variable [IsAffineHom G.X.hom]
omit [IsNonarchimedeanLocalField F] [TopologicalSpace F]

set_option synthInstance.maxHeartbeats 400000

private local instance : LieRing M.LieModule :=
  instAffineKernelLieRing (R := CommRingCat.of ↥𝒪[F]) M.group (A := CommRingCat.of ↥𝒪[F])

/-- The model tangent regarded as a vector in the ordinary Lie algebra. -/
def modelTangent (x : M.LieModule) : Additive (lieKernel G F) :=
  GenericLie.equiv ↥𝒪[F] G (M.lieMap x)

theorem modelTangent_injective : Function.Injective (modelTangent M) :=
  (GenericLie.equiv ↥𝒪[F] G).injective.comp M.lieMap_injective

theorem modelTangent_smul (r : ↥𝒪[F]) (x : M.LieModule) :
    modelTangent M (r • x) = (r : F) • modelTangent M x := by
  unfold modelTangent
  rw [map_smul, GenericLie.smul_def, map_smul]
  rfl

variable {n : ℕ} (ρ : MatrixRepresentation M.group (Fin n))

theorem modelTangent_bracket (hρ : Mono ρ.hom.hom) (x y : M.LieModule) :
    modelTangent M ⁅x, y⁆ = ⁅modelTangent M x, modelTangent M y⁆ := by
  let e := kernelBaseChangeLinearEquiv ↥𝒪[F] F M.group F
  let f := lieKernelMapLinear M.group (Algebra.ofId ↥𝒪[F] F)
  have he (z : M.LieModule) :
      modelTangent M z = targetMapLinear M.genericIso.hom F (e.symm (f z)) := rfl
  rw [he, he, he, ← targetMapLinear_lie]
  apply congrArg (targetMapLinear M.genericIso.hom F)
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, fibre_bracket ρ F hρ, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact lieKernelMapLinear_lie _ _ _

theorem modelTangent_matrix (x : M.LieModule) :
    (M.genericRep ρ).kernelDifferential F (modelTangent M x) =
      (algebraMap ↥𝒪[F] F).mapMatrix (ρ.kernelDifferential (CommRingCat.of ↥𝒪[F]) x) := by
  let e := kernelBaseChangeLinearEquiv ↥𝒪[F] F M.group F
  let f := lieKernelMapLinear M.group (Algebra.ofId ↥𝒪[F] F)
  let i := lieKernelLinearEquiv M.genericIso F
  change ((ρ.baseChange (algebraBaseMap ↥𝒪[F] F)).restrict M.genericIso.inv).tangentMatrix F
    (i (e.symm (f x))).toMul = _
  rw [MatrixRepresentation.tangentMatrix_restrict]
  change (ρ.baseChange (algebraBaseMap ↥𝒪[F] F)).tangentMatrix F
    (i.symm (i (e.symm (f x)))).toMul = _
  rw [LinearEquiv.symm_apply_apply, MatrixRepresentation.tangentMatrix_baseChange]
  change ρ.tangentMatrix F (e (e.symm (f x))).toMul = _
  rw [LinearEquiv.apply_symm_apply]
  exact ρ.tangentMatrix_naturality (Algebra.ofId ↥𝒪[F] F) x.toMul

end Model

end Langlands.Endoscopy.Weighted.IntegralExponential
