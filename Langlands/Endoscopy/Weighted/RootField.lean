import Langlands.Endoscopy.Weighted.TorusExponential
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Rational.RootPointLieGalois
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # The field of a torus character and its differential -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison

universe u
variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

variable (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))

set_option backward.isDefEq.respectTransparency false in
theorem torusValue_galois (σ : E ≃ₐ[F] E) (g : rationalPoints T.toGrp) :
    torusValue E T (characterLattice.galoisRepresentation F E T σ χ) g = σ (torusValue E T χ g) := by
  have h : rationalCoeffEquiv E (baseChanged F E T.toGrp) (rationalExtend F E T.toGrp g) =
      rationalBaseChangePoint F E T (rationalCoeffEquiv F T.toGrp g) := by
    apply (Lie.affineBaseChangeEquiv F E T.toGrp E).injective
    rw [affineBaseChangeEquiv_rationalBaseChangePoint]
    have h' (v : rationalPoints (baseChanged F E T.toGrp)) :
        Lie.affineBaseChangeEquiv F E T.toGrp E (rationalCoeffEquiv E _ v) =
          baseChangeCoeffEquiv F E T.toGrp v := by
      apply Over.OverMorphism.ext
      rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
    rw [h', baseChangeCoeffEquiv_rationalExtend]
    rfl
  unfold torusValue
  rw [h]
  exact characterValue_galoisRepresentation_rationalBaseChangePoint F E T σ χ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem torusDifferential_galois [IsAffineHom T.toGrp.X.hom] (σ : E ≃ₐ[F] E)
    (X : Additive (lieKernel T.toGrp F)) :
    torusDifferential E T (characterLattice.galoisRepresentation F E T σ χ) X =
      σ (torusDifferential E T χ X) := by
  let t := (Lie.kernelBaseChangeEquiv F E T.toGrp E).symm
    (lieKernelMap T.toGrp (Algebra.ofId F E) X.toMul)
  let f := RelativeRoot.galoisDualNumberTestMap F E σ (AlgHom.id E (DualNumber E))
  have h : Lie.galoisTestPoint F E σ (DualNumber E) T.toGrp t.val =
      Lie.affineMap ((GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp) f t.val := by
    apply (Lie.affineBaseChangeEquiv F E T.toGrp (Lie.GaloisTestAlgebra σ (DualNumber E))).injective
    refine (Lie.affineBaseChangeEquiv_galoisTestPoint F E σ _ T.toGrp t.val).trans ?_
    refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality F E T.toGrp f t.val).symm
    rw [← Lie.kernelBaseChangeEquiv_val, show Lie.kernelBaseChangeEquiv F E T.toGrp E t =
      lieKernelMap T.toGrp (Algebra.ofId F E) X.toMul from
        (Lie.kernelBaseChangeEquiv F E T.toGrp E).apply_symm_apply _]
    exact congrArg (fun y : Additive (lieKernel T.toGrp E) => y.toMul.val)
      (Lie.lieKernelMapLinear_base_fixed F E T.toGrp X σ).symm
  change (Lie.characterValue (characterLattice.galoisRepresentation F E T σ χ) t.val).val.snd = _
  erw [Lie.characterValue_galoisRepresentation, h, CocharacterDatum.characterValue_affineMap]
  rfl

private def representationStabilizer {G V : Type*} [Group G] [AddCommGroup V] [Module ℤ V]
    (ρ : Representation ℤ G V) (x : V) : Subgroup G where
  carrier := {σ | ρ σ x = x}
  one_mem' := by change ρ 1 x = x; rw [map_one]; rfl
  mul_mem' := by
    intro σ τ hσ hτ
    change ρ τ x = x at hτ
    change ρ (σ * τ) x = x
    rw [map_mul, Module.End.mul_apply, hτ]
    exact hσ
  inv_mem' := by
    intro σ hσ
    change ρ σ x = x at hσ
    change ρ σ⁻¹ x = x
    calc
      _ = ρ σ⁻¹ (ρ σ x) := by rw [hσ]
      _ = x := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- The automorphisms of the splitting field fixing the given character. -/
def torusCharacterStabilizer : Subgroup (E ≃ₐ[F] E) :=
  representationStabilizer (characterLattice.galoisRepresentation F E T) χ

/-- The field of definition inside the chosen splitting field. -/
def torusCharacterField : IntermediateField F E :=
  IntermediateField.fixedField (torusCharacterStabilizer E T χ)

def rootFieldValue (g : rationalPoints T.toGrp) : torusCharacterField E T χ :=
  ⟨torusValue E T χ g, (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => by
    rw [← torusValue_galois E T χ σ g,
      show characterLattice.galoisRepresentation F E T σ χ = χ from hσ]⟩

def rootFieldDifferential [IsAffineHom T.toGrp.X.hom] (X : Additive (lieKernel T.toGrp F)) :
    torusCharacterField E T χ :=
  ⟨torusDifferential E T χ X, (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => by
    rw [← torusDifferential_galois E T χ σ X,
      show characterLattice.galoisRepresentation F E T σ χ = χ from hσ]⟩

end Langlands.Endoscopy.Weighted
