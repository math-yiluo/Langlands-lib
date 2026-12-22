import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCasimirDecomposition
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularEvaluation

/-! # Trace Casimir operators on smooth parabolic induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  (hσ : σ.IsUnitary) (x : P.ComplexDual)

local notation "I" => P.normalizedInductionSmooth σ x
local notation "d" => indDerivative σ x
local notation "π" => P.normalizedInduction σ x
local notation "φ" => P.smoothInductionToHilbert σ x hσ

private theorem hilbert_indDerivative (X : R.lieAlgebra) (F : I) :
    φ (d X F) = HilbertSmooth.operator R π X (φ F) :=
  (P.operator_smoothInductionToHilbert σ x hσ X F).symm

private theorem inj_toHilbert : Function.Injective (φ) := by
  let : TopologicalSpace ↥I := P.smoothInductionTopology σ x
  exact (P.smoothInductionHilbertEquiv σ x hσ).injective

/-- The infinitesimal action on smooth sections, linear in the Lie algebra variable. -/
def indLie : R.lieAlgebra →ₗ[ℝ] End ℂ I where
  toFun := d
  map_add' X Y := by
    apply LinearMap.ext
    intro F
    apply inj_toHilbert hσ x
    rw [LinearMap.add_apply, map_add, hilbert_indDerivative, hilbert_indDerivative,
      hilbert_indDerivative]
    exact (HilbertSmooth.toSmooth R π).injective (Subtype.ext
      (lieDerivativeFrechet_add_left (HilbertSmooth.toSmooth R π (φ F)).prop X Y))
  map_smul' c X := by
    apply LinearMap.ext
    intro F
    rw [RingHom.id_apply, LinearMap.smul_apply, ← Complex.coe_smul]
    apply inj_toHilbert hσ x
    rw [map_smul, hilbert_indDerivative, hilbert_indDerivative]
    exact (HilbertSmooth.toSmooth R π).injective (Subtype.ext
      (lieDerivativeFrechet_smul_left (HilbertSmooth.toSmooth R π (φ F)).prop c X))

theorem indLie_apply (X : R.lieAlgebra) : indLie hσ x X = d X := rfl

theorem indLie_bracket (X Y : R.lieAlgebra) :
    indLie hσ x ⁅X, Y⁆ = indLie hσ x X * indLie hσ x Y - indLie hσ x Y * indLie hσ x X := by
  apply LinearMap.ext
  intro F
  apply inj_toHilbert hσ x
  simp only [indLie_apply, LinearMap.sub_apply, End.mul_apply, map_sub, hilbert_indDerivative]
  exact (HilbertSmooth.toSmooth R π).injective (Subtype.ext
    (lieDerivativeFrechet_lie (HilbertSmooth.toSmooth R π (φ F)).prop X Y))

/-- The trace Casimir of the ambient group. -/
def indCasimir : End ℂ I := R.traceCasimirOperator (indLie hσ x)

/-- The ambient Casimir with the split scalar of the inducing parameter removed. -/
def indCentral : End ℂ I := indCasimir hσ x - P.splitCasimirScalar x • 1

theorem indCasimir_eq_sum :
    indCasimir hσ x = ∑ i, d (R.regularTraceBasis i) * d (R.regularTraceDual i) := rfl

theorem indCasimir_translate (g : G) (F : I) :
    indCasimir hσ x (Ind P σ x g⁻¹ F) = Ind P σ x g⁻¹ (indCasimir hσ x F) := by
  have ht := R.traceCasimirOperator_adjoint (A := End ℂ I) (indLie hσ x) g
  change ∑ i, d (R.adjoint g (R.regularTraceBasis i)) *
      d (R.adjoint g (R.regularTraceDual i)) = indCasimir hσ x at ht
  conv => lhs; rw [indCasimir_eq_sum]
  conv => rhs; rw [← ht]
  simp only [LinearMap.sum_apply, End.mul_apply, indDerivative_translate hσ, map_sum]

theorem indCentral_translate (g : G) (F : I) :
    indCentral hσ x (Ind P σ x g⁻¹ F) = Ind P σ x g⁻¹ (indCentral hσ x F) := by
  simp only [indCentral, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
    indCasimir_translate, map_sub, map_smul]

set_option maxHeartbeats 500000 in
theorem indCentral_commute (X : R.lieAlgebra) : Commute (indCentral hσ x) (d X) := by
  have hc := R.traceCasimirOperator_commute (A := End ℂ I) (indLie hσ x)
    (indLie_bracket hσ x) X
  change Commute (d X) (indCasimir hσ x) at hc
  change (indCasimir hσ x - P.splitCasimirScalar x • 1) * d X =
    d X * (indCasimir hσ x - P.splitCasimirScalar x • 1)
  apply LinearMap.ext
  intro F
  simp only [End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
    map_sub, map_smul]
  exact congrArg (fun Z : End ℂ I => Z F - P.splitCasimirScalar x • d X F) hc.symm.eq

variable (Q : ParabolicPair R)

local notation "m" => Q.zeroLeviLieMap zeroLeviLieAlgebra
local notation "a" => Q.splitLieMap
local notation "H" => Q.splitCasimirBasis
local notation "H'" => Q.splitCasimirDual
local notation "N" => Q.nilCasimirVector
local notation "O" => Q.oppCasimirVector

/-- The trace Casimir of a zero Levi acting on the same smooth induced representation. -/
def indLeviCasimir : End ℂ I :=
  Q.zeroLevi.traceCasimirOperator ((indLie hσ x).comp (m).toLinearMap)

theorem indLeviCasimir_eq_sum :
    indLeviCasimir hσ x Q =
      ∑ i, d (m (Q.zeroLevi.regularTraceBasis i)) * d (m (Q.zeroLevi.regularTraceDual i)) := rfl

theorem indCentral_commute_levi : Commute (indCentral hσ x) (indLeviCasimir hσ x Q) := by
  rw [indLeviCasimir_eq_sum]
  exact Commute.sum_right _ _ _ fun _ _ =>
    (indCentral_commute hσ x _).mul_right (indCentral_commute hσ x _)

theorem indCasimir_decomposition :
    indCasimir hσ x = indLeviCasimir hσ x Q +
      (∑ i, (d (a (H i)) * d (a (H' i)) - (2 * (Q.rho (H i) : ℂ)) • d (a (H' i)))) +
      ∑ i, (d (N i) * d (O i) + d (N i) * d (O i)) := by
  unfold indCasimir
  rw [Q.traceCasimirOperator_decomposition (A := End ℂ I) (indLie hσ x) (indLie_bracket hσ x)]
  congr 2
  unfold ParabolicPair.orderedSplitCasimir
  refine Finset.sum_congr rfl fun i _ => ?_
  apply LinearMap.ext
  intro F
  simp only [indLie_apply, LinearMap.sub_apply, LinearMap.smul_apply, ← Complex.coe_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
