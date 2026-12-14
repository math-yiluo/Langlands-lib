import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalBlockCenter

/-! # The trace-corrected block center on intertwiners -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open Langlands.Automorphic.ComplexPlaceParameter Langlands.Classification.SegmentProductCuspidalEmbedding
open EnvelopingCharacterShift UniversalEnvelopingAlgebra
open private traceForm traceForm_lie from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalBlockCenter
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (s : Fin B.length → ℂ) (p : Fin B.length)
local notation "M" => blockRanks B Unit
local notation "D" => RealReductiveGroup.complexLieAlgebra (glReal (B.size p))
local notation "t" => s p + (blockHalfExponent B.size p : ℂ)
local notation "e" => realOrdinaryLieMatrix (B.size p)

/-- The Lie inclusion in the coordinates of the block action. -/
def realDiagonalBlockDirection : D →ₗ⁅ℂ⁆ GLProd ℂ M :=
  (matrixFactorLieInclusion M ((),p)).comp (e).toLieHom

/-- The scalar added by the normalized inducing twist on one block. -/
def realDiagonalBlockScalar (X : D) : ℂ := ((e) X).trace * (t)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (R : (glReal (B.size p)).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (G : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W)

private def twistedAction : UniversalEnvelopingAlgebra ℂ D →ₐ[ℂ] Module.End ℂ W :=
  (lift ℂ G).comp ((LieEnvelopingEquiv.map (matrixFactorLieInclusion M ((),p))).comp
    ((shift (traceForm (B.size p) t) (traceForm_lie (B.size p) t)).comp
      (LieEnvelopingEquiv.enveloping (e)).toAlgHom))

private theorem twistedAction_generator (X : D) (w : W) :
    twistedAction B s p G (ι ℂ X) w = G (realDiagonalBlockDirection B p X) w +
      (-realDiagonalBlockScalar B s p X) • w := by
  rw [twistedAction,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    LieEnvelopingEquiv.enveloping_generator,shift_ι,map_add,LieEnvelopingEquiv.map_generator,
    AlgHom.commutes,map_add,lift_ι_apply,AlgHom.commutes,LinearMap.add_apply,Module.algebraMap_end_apply]
  rfl

/-- An intertwiner up to the positive trace term is exactly equivariant for the
negatively shifted embedding of the center. -/
def RealDiagonalBlockCenterActionStatement : Prop :=
  (∀ X v, G (realDiagonalBlockDirection B p X) (f v) =
    realDiagonalBlockScalar B s p X • f v + f (R X v)) →
  ∀ (z : (glReal (B.size p)).envelopingCenter) v,
    lift ℂ G (realDiagonalBlockCenter B s p z).val (f v) = f (lift ℂ R z.val v)

theorem realDiagonalBlockCenter_action : RealDiagonalBlockCenterActionStatement B s p R G f := by
  intro h z
  suffices ∀ u : UniversalEnvelopingAlgebra ℂ D, ∀ v,
      twistedAction B s p G u (f v) = f (lift ℂ R u v) from this z.val
  intro u
  have hsurj : Function.Surjective (mkAlgHom ℂ D) :=
    RingCon.mkₐ_surjective (α := ℂ) (ringCon ℂ D)
  obtain ⟨a,rfl⟩ := hsurj u
  induction a using TensorAlgebra.induction with
  | algebraMap c =>
    intro v
    simp only [AlgHom.commutes,Module.algebraMap_end_apply,map_smul]
  | «ι» X =>
    intro v
    change twistedAction B s p G (ι ℂ X) (f v) = f (lift ℂ R (ι ℂ X) v)
    rw [twistedAction_generator,h,lift_ι_apply,neg_smul]
    abel
  | mul a b ha hb =>
    intro v
    simp only [map_mul,Module.End.mul_apply,hb,ha]
  | add a b ha hb =>
    intro v
    simp only [map_add,LinearMap.add_apply,ha,hb]

#check RealDiagonalBlockCenterActionStatement
end Langlands.NormalizedIntertwining.Archimedean
