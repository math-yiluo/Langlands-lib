import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInducedCasimir
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMomentDerivative
import Langlands.Representation.RealReductive.SmoothInductionLeviValues

/-! # Casimir evaluation at the identity on smooth induced sections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module _root_.Polynomial

universe u v b

theorem map_aeval_apply_of_intertwines {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (L : U →ₗ[ℂ] V) (T : End ℂ U) (T' : End ℂ V)
    (h : ∀ u, L (T u) = T' (L u)) (p : ℂ[X]) (u : U) :
    L (aeval T p u) = aeval T' p (L u) := by
  have hpow (n : ℕ) : L ((T ^ n) u) = (T' ^ n) (L u) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, h, ih]
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, End.mul_apply, Module.algebraMap_end_apply, map_smul, hpow]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  (hσ : σ.IsUnitary) (x : P.ComplexDual)

/-- Regular trace Casimir on the smooth vectors of a Hilbert representation. -/
def smoothTraceCasimir (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G) :
    End ℂ (HilbertSmooth R π) :=
  ∑ i, HilbertSmooth.operator R π (R.regularTraceBasis i) *
    HilbertSmooth.operator R π (R.regularTraceDual i)

local notation "I" => P.normalizedInductionSmooth σ x
local notation "U" => HilbertSmooth P.zeroLevi σ
local notation "d" => indDerivative σ x
local notation "m" => P.zeroLeviLieMap zeroLeviLieAlgebra

/-- Identity evaluation with values in the smooth vectors of the zero Levi. -/
def leviEval : I →ₗ[ℂ] U :=
  (P.smoothLeviEvaluation σ x).toLinearMap.comp (P.smoothInductionToHilbert σ x hσ)

theorem leviEval_val (F : I) :
    HilbertSmooth.derivative P.zeroLevi σ [] (leviEval hσ x F) = F.val 1 := by
  have h := P.smoothInductionLeviValues_apply σ x hσ F 1
  rw [ParabolicPair.smoothInductionLeviValues, inv_one, map_one, End.one_apply] at h
  exact h

theorem smoothVector_injective (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G) :
    Function.Injective (HilbertSmooth.derivative R π []) :=
  fun _ _ h => (HilbertSmooth.toSmooth R π).injective (Subtype.ext h)

theorem leviEval_derivative (X : P.zeroLevi.lieAlgebra) (F : I) :
    leviEval hσ x (d (m X) F) = HilbertSmooth.operator P.zeroLevi σ X (leviEval hσ x F) := by
  let φ := P.smoothInductionToHilbert σ x hσ
  have hd : φ (d (m X) F) =
      HilbertSmooth.operator R (P.normalizedInduction σ x) (m X) (φ F) :=
    (P.operator_smoothInductionToHilbert σ x hσ _ _).symm
  change P.smoothLeviEvaluation σ x (φ (d (m X) F)) = _
  rw [hd]
  symm
  exact (HilbertSmooth.toSmooth P.zeroLevi σ).injective (Subtype.ext
    (P.hasLieDerivative_smoothHilbertEvaluation σ x X (φ F)).lieDerivativeFrechet_eq)

theorem leviEval_split (X : P.splitPart) (F : I) :
    leviEval hσ x (d (P.splitLieMap X) F) =
      (x X + (P.rho X : ℂ)) • leviEval hσ x F := by
  apply smoothVector_injective P.zeroLevi σ
  rw [map_smul, leviEval_val, leviEval_val, indDerivative_split_one]

theorem leviEval_nil {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ P.nilradical) (F : I) :
    leviEval hσ x (d X F) = 0 := by
  apply smoothVector_injective P.zeroLevi σ
  rw [map_zero, leviEval_val, indDerivative_nil_one σ x hX]

theorem leviEval_leviCasimir (F : I) :
    leviEval hσ x (indLeviCasimir hσ x P F) = smoothTraceCasimir P.zeroLevi σ (leviEval hσ x F) := by
  simp only [indLeviCasimir_eq_sum, smoothTraceCasimir, LinearMap.sum_apply, End.mul_apply,
    map_sum, leviEval_derivative]

private theorem leviEval_split_product (X Y : P.splitPart) (F : I) :
    leviEval hσ x (d (P.splitLieMap X) (d (P.splitLieMap Y) F)) -
      (2 * (P.rho X : ℂ)) • leviEval hσ x (d (P.splitLieMap Y) F) =
    ((x X - (P.rho X : ℂ)) * (x Y + (P.rho Y : ℂ))) • leviEval hσ x F := by
  simp only [leviEval_split]
  module

theorem leviEval_indCentral (F : I) :
    leviEval hσ x (indCentral hσ x F) = smoothTraceCasimir P.zeroLevi σ (leviEval hσ x F) := by
  rw [indCentral, indCasimir_decomposition hσ x P]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, End.mul_apply,
    End.one_apply, LinearMap.smul_apply, map_sub, map_add, map_sum, map_smul,
    leviEval_leviCasimir, leviEval_nil hσ x (P.nilCasimirVector_mem _), leviEval_split_product,
    ParabolicPair.splitCasimirScalar, Finset.sum_smul, add_zero, Finset.sum_const_zero, add_sub_cancel_right]

/-- A polynomial annihilating the inducing Casimir annihilates the adjusted
ambient Casimir at every complex inducing parameter. -/
theorem aeval_indCentral_eq_zero (p : ℂ[X]) (hp : aeval (smoothTraceCasimir P.zeroLevi σ) p = 0) :
    aeval (indCentral hσ x) p = 0 := by
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  have ht := map_aeval_apply_of_intertwines (Ind P σ x g⁻¹) (indCentral hσ x) (indCentral hσ x)
    (fun f => (indCentral_translate hσ x g f).symm) p F
  have he := map_aeval_apply_of_intertwines (leviEval hσ x) (indCentral hσ x)
    (smoothTraceCasimir P.zeroLevi σ) (leviEval_indCentral hσ x) p (Ind P σ x g⁻¹ F)
  rw [← ht, hp, LinearMap.zero_apply] at he
  have h := congrArg (HilbertSmooth.derivative P.zeroLevi σ []) he
  rw [leviEval_val, map_zero] at h
  change (aeval (indCentral hσ x) p F).val ((g⁻¹)⁻¹ * 1) = 0 at h
  rw [inv_inv, mul_one] at h
  exact h

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
