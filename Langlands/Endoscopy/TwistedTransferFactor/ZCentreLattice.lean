import Langlands.Endoscopy.DualTorus
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctor
import Langlands.GroupScheme.ZExtension

/-! # Extension of dual centre maps over a splitting field -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme
open Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u v

namespace CentreLattice

/-- Points of the complex diagonalizable group with character module `M`.
The module may have torsion. -/
abbrev Points (M : Type*) [AddCommGroup M] := Multiplicative M →* ℂˣ

/-- Precomposition on complex points, with the full integral character module. -/
def pull {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N) :
    Points N →* Points M where
  toFun χ := χ.comp f.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The map on fundamental groups induced by the projection of a z-extension. -/
abbrev projection {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
    {H : GroupScheme (Spec (CommRingCat.of F))} (z : ZExtension H) :=
  fundamentalGroupMap F E z.H H z.isZExtension.source_reductive
    z.isZExtension.target_reductive z.p

end CentreLattice

open CentreLattice

/-- For a z-extension, the character module of the new dual centre is finite free.
The projection on fundamental groups lifts through any surjective presentation of
the old module. Dually this extends the given map of centres continuously. -/
def ZCentreLatticeStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
    (H : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension H),
    let A := fundamentalGroup F z.H E z.isZExtension.source_reductive
    let B := fundamentalGroup F H E z.isZExtension.target_reductive
    Module.Finite ℤ A ∧ Module.Free ℤ A ∧
    ∀ (M : Type v) [AddCommGroup M] (q : M →ₗ[ℤ] B), Function.Surjective q →
      ∃ l : A →ₗ[ℤ] M, q.comp l = projection E z ∧
        (letI := evaluationTopology M
         letI := evaluationTopology A
         Continuous (pull l)) ∧
        (pull l).comp (pull q) = pull (projection E z)

end Langlands.Endoscopy.TwistedTransferFactor
