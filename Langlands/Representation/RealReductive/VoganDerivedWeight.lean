import Langlands.Representation.RealReductive.VoganNilradicalBasis
import Langlands.Representation.RealReductive.VoganSplitCentralizer

/-! # Vanishing of the shifted compact weight on the derived Levi -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

private theorem vanishes_on_derived {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : R.lieAlgebra →ₗ[ℝ] E) (hf : ∀ X Y : R.lieAlgebra, f ⁅X,Y⁆ = 0) (Z : R.lieAlgebra)
    (hZ : Z ∈ LieAlgebra.derivedSeries ℝ R.lieAlgebra 1) : f Z = 0 := by
  have h : (LieAlgebra.derivedSeries ℝ R.lieAlgebra 1).toSubmodule ≤ LinearMap.ker f := by
    change (⁅(⊤ : LieIdeal ℝ R.lieAlgebra), (⊤ : LieIdeal ℝ R.lieAlgebra)⁆).toSubmodule ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨X, -, Y, -, rfl⟩
    exact hf X Y
  exact h hZ

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- The kernel of the Levi projection is stable under the complex Levi. -/
theorem lie_mem_ambientNilradical (X : Q.levi.group.complexLieAlgebra)
    (Y : R.complexLieAlgebra) (hY : Y ∈ Q.ambientNilradical) :
    ⁅Q.levi.complexInclusion X,Y⁆ ∈ Q.ambientNilradical := by
  obtain ⟨Z,hZ,rfl⟩ := hY
  refine ⟨⁅Q.leviToLie X,Z⁆,?_,rfl⟩
  change Q.projection ⁅Q.leviToLie X,Z⁆ = 0
  change Q.projection Z = 0 at hZ
  rw [LieHom.map_lie,hZ,lie_zero]

/-- The complex Levi action on the nilradical in the ambient Lie algebra. -/
def nilradicalAd : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Q.ambientNilradical where
  toFun X := (LieAlgebra.ad ℂ _ (Q.levi.complexInclusion X)).restrict
    (Q.lie_mem_ambientNilradical X)
  map_add' X Y := by
    refine LinearMap.ext fun Z => Subtype.ext ?_
    change ⁅Q.levi.complexInclusion (X+Y),Z.val⁆ = ⁅Q.levi.complexInclusion X,Z.val⁆ +
      ⁅Q.levi.complexInclusion Y,Z.val⁆
    rw [map_add,add_lie]
  map_smul' c X := by
    refine LinearMap.ext fun Z => Subtype.ext ?_
    change ⁅Q.levi.complexInclusion (c • X),Z.val⁆ = c • ⁅Q.levi.complexInclusion X,Z.val⁆
    rw [map_smul,smul_lie (R := ℂ) c (Q.levi.complexInclusion X) Z.val]
  map_lie' {X Y} := by
    refine LinearMap.ext fun Z => Subtype.ext ?_
    change ⁅Q.levi.complexInclusion ⁅X,Y⁆,Z.val⁆ =
      ⁅Q.levi.complexInclusion X,⁅Q.levi.complexInclusion Y,Z.val⁆⁆ -
      ⁅Q.levi.complexInclusion Y,⁅Q.levi.complexInclusion X,Z.val⁆⁆
    rw [LieHom.map_lie, eq_sub_iff_add_eq, ← leibniz_lie]

theorem trace_nilradicalAd_derived (X : Q.levi.group.lieAlgebra)
    (hX : X ∈ LieAlgebra.derivedSeries ℝ Q.levi.group.lieAlgebra 1) :
    LinearMap.trace ℂ _ (Q.nilradicalAd ((1 : ℂ) ⊗ₜ[ℝ] X)) = 0 := by
  let f := ((LinearMap.trace ℂ _).comp Q.nilradicalAd.toLinearMap).restrictScalars ℝ
  refine vanishes_on_derived (R := Q.levi.group)
    (f.comp (TensorProduct.mk ℝ ℂ Q.levi.group.lieAlgebra 1)) ?_ X hX
  intro Y Z
  change LinearMap.trace ℂ _ (Q.nilradicalAd ((1 : ℂ) ⊗ₜ[ℝ] ⁅Y,Z⁆)) = 0
  rw [show (1 : ℂ) ⊗ₜ[ℝ] ⁅Y,Z⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, (1 : ℂ) ⊗ₜ[ℝ] Z⁆ by
    rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul], LieHom.map_lie,
    LieRing.of_associative_ring_bracket, map_sub, LinearMap.trace_mul_comm, sub_self]

end VoganThetaParabolic

namespace VoganCharacterData

variable (γ : VoganCharacterData R)
local notation "Q" => γ.thetaParabolic
local notation "L" => γ.thetaParabolic.levi.group

theorem trace_generator_derived (X : (L).lieAlgebra)
    (hX : X ∈ LieAlgebra.derivedSeries ℝ (L).lieAlgebra 1) :
    R.lieAlgebraTraceForm γ.gradingGenerator ((Q).levi.lieInclusion X) = 0 := by
  refine vanishes_on_derived (R := L)
    ((R.lieAlgebraTraceForm γ.gradingGenerator).comp (Q).levi.lieInclusion.toLinearMap) ?_ X hX
  intro Y Z
  have hc : ⁅(Q).levi.lieInclusion Y, (γ.gradingGenerator : R.lieAlgebra)⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (γ.levi_commute_generator Y).eq)
  change R.lieAlgebraTraceForm γ.gradingGenerator ((Q).levi.lieInclusion ⁅Y,Z⁆) = 0
  rw [LieHom.map_lie, R.lieAlgebraTraceForm_symmetric, R.lieAlgebraTraceForm_lie_left,
    hc, map_zero, neg_zero]

/-- The shifted differential annihilates the compact Cartan directions in the derived Levi. -/
theorem shiftedWeight_derived (X : (L).lieAlgebra)
    (hX : X ∈ LieAlgebra.derivedSeries ℝ (L).lieAlgebra 1)
    (h : (Q).levi.lieInclusion X ∈ γ.cartan.compactLie) :
    (γ.weight - γ.cartan.rhoParabolic γ.weight)
      (γ.cartan.ofReal ⟨(Q).levi.lieInclusion X, h.1⟩) = 0 := by
  let Y : γ.cartan.compactLie := ⟨_,h⟩
  let H := γ.cartan.ofReal ⟨(Q).levi.lieInclusion X, h.1⟩
  have hw : γ.weight H = 0 := by
    apply Complex.ext (γ.weight_compact_re Y)
    exact (γ.cartan.trace_compactDual γ.weight Y).symm.trans (γ.trace_generator_derived X hX)
  have ht := γ.trace_nilradical H ((Q).nilradicalAd ((1 : ℂ) ⊗ₜ[ℝ] X)) (fun _ => rfl)
  rw [(Q).trace_nilradicalAd_derived X hX] at ht
  exact sub_eq_zero.mpr (hw.trans ((mul_eq_zero.mp ht.symm).resolve_left (by norm_num)).symm)

end VoganCharacterData
end Langlands.RealReductive
