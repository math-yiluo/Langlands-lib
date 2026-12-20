import Langlands.GroupScheme.Lie.GaloisTowerCharacterValue
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # Galois-equivariant values and differentials of torus characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme GroupScheme.Lie

universe u

set_option backward.isDefEq.respectTransparency false

section Values

variable {K : Type u} [Field K] {T : CommGroupScheme (Spec (CommRingCat.of K))}

/-- A point defines a homomorphism on the character lattice. -/
def pointValue (t : AffinePoints T.toGrp K) : characterLattice T →+ Additive Kˣ where
  toFun χ := Additive.ofMul (characterValue χ t)
  map_zero' := congrArg Additive.ofMul (IndependentWeightProduct.characterValue_zero t)
  map_add' χ ψ := congrArg Additive.ofMul (IndependentWeightProduct.characterValue_add χ ψ t)

private theorem tangent_fst (χ : characterLattice T) (X : lieKernel T.toGrp K) :
    (characterValue χ X.val : DualNumber K).fst = 1 := by
  have h := CoordinateWeights.characterValue_affineMap (TrivSqZeroExt.fstHom K K K) χ X.val
  change characterValue χ (reduction T.toGrp X.val) = _ at h
  rw [show reduction T.toGrp X.val = 1 from X.property, characterValue,
    MonObj.one_comp, map_one] at h
  exact (congrArg (fun z : Kˣ => z.val) h).symm

/-- A tangent vector defines an additive homomorphism on the character lattice. -/
def tangentValue (X : lieKernel T.toGrp K) : characterLattice T →+ K where
  toFun χ := (characterValue χ X.val : DualNumber K).snd
  map_zero' := by rw [IndependentWeightProduct.characterValue_zero]; rfl
  map_add' χ ψ := by
    rw [IndependentWeightProduct.characterValue_add, Units.val_mul, TrivSqZeroExt.snd_mul,
      tangent_fst, tangent_fst, one_smul, MulOpposite.op_one, one_smul, add_comm]

end Values

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  (T : CommGroupScheme (Spec (CommRingCat.of K)))

local notation "T_L" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap K L)) T

/-- Extend the original tangent vector and view it over the splitting field. -/
def tangentExtension (X : lieKernel T.toGrp K) : lieKernel (T_L).toGrp L :=
  (kernelBaseChangeEquiv K L T.toGrp L).symm (lieKernelMap T.toGrp (Algebra.ofId K L) X)

theorem pointValue_galois (t : AffinePoints T.toGrp K) (σ : L ≃ₐ[K] L)
    (χ : characterLattice T_L) :
    let v := pointValue (T := T_L) (rationalBaseChangePoint K L T t)
    ((v (characterLattice.galoisRepresentation K L T σ χ)).toMul : L) = σ ((v χ).toMul : L) :=
  characterValue_galoisRepresentation_rationalBaseChangePoint K L T σ χ t

set_option maxHeartbeats 800000 in
theorem tangentValue_galois (X : lieKernel T.toGrp K) (σ : L ≃ₐ[K] L)
    (χ : characterLattice T_L) :
    let v := tangentValue (T := T_L) (tangentExtension K L T X)
    v (characterLattice.galoisRepresentation K L T σ χ) = σ (v χ) := by
  let θ := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) σ.symm.toAlgHom
  have hθ (m : L) : θ (algebraMap L (DualNumber L) (σ m)) = algebraMap L (DualNumber L) m :=
    TrivSqZeroExt.ext (σ.symm_apply_apply m) (map_zero σ.symm)
  let y := (tangentExtension K L T X).val
  have h : affineMap T.toGrp θ (affineBaseChangeEquiv K L T.toGrp (DualNumber L) y) =
      affineBaseChangeEquiv K L T.toGrp (DualNumber L) y := by
    have hy : affineBaseChangeEquiv K L T.toGrp (DualNumber L) y =
        affineMap T.toGrp (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) (Algebra.ofId K L)) X.val :=
      congrArg Subtype.val ((kernelBaseChangeEquiv K L T.toGrp L).apply_symm_apply _)
    rw [hy, ← affineMap_comp]
    refine congrArg (fun f => affineMap T.toGrp f X.val) ?_
    apply AlgHom.ext
    intro z
    apply TrivSqZeroExt.ext
    · exact σ.symm.commutes z.fst
    · exact σ.symm.commutes z.snd
  have he := GaloisPointComparison.characterValue_galoisRepresentation_untwist
    K L σ T χ θ hθ y y h
  have hs := congrArg (fun a : (DualNumber L)ˣ => a.val.snd) he
  exact (σ.apply_symm_apply _).symm.trans (congrArg σ hs)

end Langlands.Endoscopy.Weighted.LocalExp
