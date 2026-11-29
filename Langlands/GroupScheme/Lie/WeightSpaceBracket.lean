import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Torus.Weights

/-! # The bracket respects the actual torus weight spaces -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Adjoint conjugation over any test algebra preserves the actual Lie bracket. -/
theorem adjoint_lie (A : Type u) [CommRing A] [Algebra k A] (g : AffinePoints G A)
    (x y : Additive (lieKernel G A)) :
    adjoint G A g ⁅x, y⁆ = ⁅adjoint G A g x, adjoint G A g y⁆ := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  apply kernelDifferential_injective (A := A) ρ hρ.mono_overHom
  let U : GL (Fin n) A := ρ.affineMatrix (CommAlgCat.of (CommRingCat.of k) A) g
  have hmul (X Y : Matrix (Fin n) (Fin n) A) :
      (U.val * X * (U⁻¹).val) * (U.val * Y * (U⁻¹).val) =
        U.val * (X * Y) * (U⁻¹).val :=
    eq_divp_iff_mul_eq.2 ((U.mk_semiconjBy X).mul_right (U.mk_semiconjBy Y)).eq.symm
  simp only [ρ.kernelDifferential_commutator A, MatrixRepresentation.kernelDifferential_apply,
    adjoint_toMul, ρ.tangentMatrix_conjugation]
  change U.val * ρ.tangentMatrix A (⁅x, y⁆ : Additive (lieKernel G A)).toMul * (U⁻¹).val = _
  rw [← ρ.kernelDifferential_apply, ρ.kernelDifferential_commutator, mul_sub, sub_mul]
  simp only [MatrixRepresentation.kernelDifferential_apply, hmul, U]

/-- Brackets of weight vectors have the sum of their weights. -/
theorem lie_mem_weightSpace_add {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) {a b : characterLattice T} {x y : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace i a) (hy : y ∈ weightSpace i b) :
    ⁅x, y⁆ ∈ weightSpace i (a + b) := by
  intro A _ _ t
  have hval : characterValue (a + b) t = characterValue a t * characterValue b t := by
    unfold characterValue
    rw [comp_groupHom_add, map_mul]
  rw [lieKernelMapLinear_lie, adjoint_lie, hx A t, hy A t, smul_lie, lie_smul,
    smul_smul, hval, Units.val_mul]

/-- The bracket of vectors in character weight spaces belongs to the space for the sum
of their characters. -/
def WeightSpaceBracketStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G),
    ∀ (a b : characterLattice T) (x y : Additive (lieKernel G k)),
      x ∈ weightSpace i a → y ∈ weightSpace i b → ⁅x, y⁆ ∈ weightSpace i (a + b)

theorem weightSpaceBracket : WeightSpaceBracketStatement.{u} := by
  intro k _ G _ _ T i a b x y hx hy
  exact lie_mem_weightSpace_add i hx hy

end Langlands.GroupScheme.Lie
