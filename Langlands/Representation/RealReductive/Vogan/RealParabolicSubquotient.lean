import Langlands.Representation.RealReductive.Vogan.RealParabolicCoefficient
import Langlands.Representation.RealReductive.Vogan.GradedParabolicSubquotient

/-! # Levi embeddings and subquotients of a real parabolic pair -/
set_option autoImplicit false
open scoped TensorProduct
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra

variable (H : P.splitPart)
local notation "A" => P.realParabolicSplitVector H

private theorem bracket_levi (Y : R.lieAlgebra) (hY : (Y : 𝔸) ∈ P.leviLie) :
    ⁅(A).val, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = (0 : R.complexLieAlgebra) := by
  have h : ⁅P.splitLieMap H, Y⁆ = 0 := by
    apply Subtype.ext
    change (H : 𝔸) * Y.val - Y.val * H.val = 0
    exact sub_eq_zero.mpr ((P.mem_leviLie.mp hY).2 H H.prop).symm.eq
  rw [coe_realParabolicSplitVector, LieAlgebra.ExtendScalars.bracket_tmul, h, TensorProduct.tmul_zero]

private theorem bracket_zeroLevi (X : P.zeroLevi.lieAlgebra) :
    ⁅A, P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X)⁆ = 0 := by
  apply Subtype.ext
  exact bracket_levi P H (P.zeroLeviLieMap hz X) (P.zeroLeviToLevi hz X).property

private theorem bracket_split (Y : P.splitPart) : ⁅A, P.realParabolicSplitVector Y⁆ = 0 := by
  apply Subtype.ext
  exact bracket_levi P H (P.splitLieMap Y) (P.splitPart_le_leviLie Y.prop)

/-- The grading element acts by one on the whole real nilradical. -/
def GradesNilradical : Prop := ∀ (X : R.lieAlgebra), (X : 𝔸) ∈ P.nilradical → ⁅P.splitLieMap H, X⁆ = X

private theorem bracket_nil (hH : P.GradesNilradical H) (X : R.lieAlgebra)
    (hX : (X : 𝔸) ∈ P.nilradical) :
    ⁅A, P.realParabolicNilVector X hX⁆ = P.realParabolicNilVector X hX := by
  apply Subtype.ext
  change ⁅(A).val, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = (1 : ℂ) ⊗ₜ[ℝ] X
  rw [coe_realParabolicSplitVector, LieAlgebra.ExtendScalars.bracket_tmul, hH X hX, one_mul]

variable (W : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair) (ν : P.ComplexDual)
  (E : ModuleRep.{v,u,w} P.realParabolicPair) (i : W.Space →ₗ[ℂ] E.Space)
local notation "Z" => P.realParabolicCoefficient W ν
local notation "D" => (E.lieAction A - (ν H + (P.rho H : ℂ)) • LinearMap.id : Module.End ℂ E.Space)

/-- A compact and Levi embedding, without a condition on the nilradical. -/
def RealParabolicLeviEmbedding : Prop :=
  Function.Injective i ∧ (∀ k x, i (W.groupAction k x) = E.groupAction k (i x)) ∧
  (∀ (X : P.zeroLevi.lieAlgebra) x,
    E.lieAction (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X)) (i x) = i (W.lieAction (1 ⊗ₜ[ℝ] X) x)) ∧
  ∀ (Y : P.splitPart) x, E.lieAction (P.realParabolicSplitVector Y) (i x) = (ν Y + (P.rho Y : ℂ)) • i x

private theorem bracket_projection (hH : P.GradesNilradical H)
    (hi : P.RealParabolicLeviEmbedding W ν E i) (X : P.complexParabolicLie) :
    ⁅A, ⁅A, X⁆⁆ = ⁅A, X⁆ ∧ ∀ x, E.lieAction (X - ⁅A, X⁆) (i x) = i ((Z).lieAction X x) := by
  let S : Submodule ℂ P.complexParabolicLie :=
    { carrier := {Y | ⁅A, ⁅A, Y⁆⁆ = ⁅A, Y⁆ ∧
        ∀ x, E.lieAction (Y - ⁅A, Y⁆) (i x) = i (P.realParabolicCoefficientLie W ν Y x)}
      zero_mem' := by simp
      add_mem' := by
        rintro Y T ⟨hy, hy'⟩ ⟨ht, ht'⟩
        constructor
        · rw [lie_add, lie_add, hy, ht]
        · intro x
          rw [lie_add, add_sub_add_comm, map_add, LinearMap.add_apply, hy', ht', map_add,
            LinearMap.add_apply, map_add]
      smul_mem' := by
        rintro a Y ⟨hy, hy'⟩
        constructor
        · rw [lie_smul, lie_smul, hy]
        · intro x
          rw [lie_smul, ← smul_sub, map_smul, LinearMap.smul_apply, hy', map_smul,
            LinearMap.smul_apply, map_smul] }
  refine P.complexParabolicLie_le_of_directions S ?_ ?_ ?_ X
  · intro Y
    constructor
    · rw [bracket_zeroLevi, lie_zero]
    · intro x
      rw [bracket_zeroLevi, sub_zero, realParabolicCoefficientLie_zeroLevi, hi.2.2.1]
  · intro Y
    constructor
    · rw [bracket_split, lie_zero]
    · intro x
      rw [bracket_split, sub_zero, realParabolicCoefficientLie_split, hi.2.2.2, map_smul]
  · intro Y hY
    constructor
    · rw [bracket_nil P H hH, bracket_nil P H hH]
    · intro x
      rw [bracket_nil P H hH, sub_self, map_zero, LinearMap.zero_apply,
        realParabolicCoefficientLie_nil, map_zero]

private theorem shifted_commutator (X : P.complexParabolicLie) (x : E.Space) :
    D (E.lieAction X x) = E.lieAction X (D x) + E.lieAction ⁅A, X⁆ x := by
  rw [LieHom.map_lie, Ring.lie_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
    Module.End.mul_apply]
  abel

theorem realParabolicGradedEmbedding (hH : P.GradesNilradical H)
    (hi : P.RealParabolicLeviEmbedding W ν E i) : E.GradedParabolicEmbedding Z D i := by
  refine ⟨hi.1, ?_, hi.2.1, ?_, ?_⟩
  · intro x
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hi.2.2.2, sub_self]
  · intro k x
    have h := E.isGKModule.2.2.2 k A x
    change E.groupAction k (E.lieAction A x) = E.lieAction (P.realParabolicAdjoint k A) _ at h
    rw [realParabolicAdjoint_split] at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, h]
  · intro X
    obtain ⟨he, he'⟩ := bracket_projection P H W ν E i hH hi X
    refine ⟨E.lieAction (X - ⁅A, X⁆), E.lieAction ⁅A, X⁆, by rw [map_sub, sub_add_cancel], he', ?_, ?_⟩
    · intro x
      rw [shifted_commutator, lie_sub, he, sub_self, map_zero, LinearMap.zero_apply, add_zero]
    · intro x
      rw [shifted_commutator, he]

/-- A copy of the inducing representation for the compact group and both
Levi directions yields a subquotient for the full parabolic pair. -/
def RealParabolicSubquotientStatement : Prop :=
  P.GradesNilradical H → P.RealParabolicLeviEmbedding W ν E i →
  ∃ (U : ModuleRep.{v,u,w} P.realParabolicPair) (j : U.Space →ₗ[ℂ] E.Space) (q : U.Space →ₗ[ℂ] W.Space),
    U.Intertwines E j ∧ Function.Injective j ∧ U.Intertwines Z q ∧ Function.Surjective q

theorem realParabolicSubquotient : P.RealParabolicSubquotientStatement H W ν E i := by
  intro hH hi
  obtain ⟨U, j, q, hj, hj', hq, hq', _⟩ := E.gradedParabolicSubquotient Z D i
    (P.realParabolicGradedEmbedding H W ν E i hH hi)
  exact ⟨U, j, q, hj, hj', hq, hq'⟩

#check RealParabolicSubquotientStatement
end Langlands.RealReductive.ParabolicPair
