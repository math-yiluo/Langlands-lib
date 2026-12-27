import Langlands.Endoscopy.TwistedTransferFactor.TorusQuotient
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingStatement
import Mathlib.FieldTheory.IsSepClosed

/-! # A norm torus and projection over the ground field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme

universe u
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Pullback of geometric characters along the given projection. -/
def normPullback (K : Type u) [Field K] [Algebra F K] (p : T ⟶ U) :
    characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U) →+
    characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) where
  toFun x := (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ x
  map_zero' := by simp
  map_add' _ _ := by rw [Preadditive.comp_add]

/-- A projection over the ground field identifying the target's geometric characters
with the invariant lattice. -/
def IsNormProjection (θ : T ≅ T) (p : T ⟶ U) : Prop :=
  IsTorus U.toGrp ∧ ∀ (K : Type u) [Field K] [Algebra F K] [IsSepClosed K],
    InvariantLatticeMap ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso θ)
      (normPullback K p)

/-- Existence of the norm projection for an arbitrary ground-field automorphism. -/
def NormProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ θ : T ≅ T, ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (p : T ⟶ U),
      IsNormProjection θ p ∧ θ.hom ≫ p = p

end Langlands.Endoscopy.TwistedTransferFactor
