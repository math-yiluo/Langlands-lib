import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInducedCasimir
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMeromorphicCoefficients

/-! # Commuting Casimir operators on evaluation families -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.Meromorphic Module _root_.Polynomial

universe u v b a

section Precomp

variable {Z : Type*} {W : Z → Type*} [∀ z, AddCommGroup (W z)] [∀ z, Module ℂ (W z)]
  {V : Type a} [AddCommGroup V] [Module ℂ V]

/-- Precompose each member of a family of linear maps with the corresponding
endomorphism. -/
def familyPrecomp (V : Type a) [AddCommGroup V] [Module ℂ V] (T : ∀ z, End ℂ (W z)) :
    End ℂ (∀ z, W z →ₗ[ℂ] V) where
  toFun L z := (L z).comp (T z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem familyPrecomp_apply (T : ∀ z, End ℂ (W z)) (L : ∀ z, W z →ₗ[ℂ] V)
    (z : Z) (F : W z) : familyPrecomp V T L z F = L z (T z F) := rfl

theorem familyPrecomp_commute_mul (T : ∀ z, End ℂ (W z)) (f : Z → ℂ) :
    Commute (familyPrecomp V T) (familyMul _ f) := rfl

theorem familyPrecomp_commute {T T' : ∀ z, End ℂ (W z)} (h : ∀ z, Commute (T z) (T' z)) :
    Commute (familyPrecomp V T) (familyPrecomp V T') := by
  apply LinearMap.ext
  intro L
  funext z
  exact congrArg (L z).comp (h z).symm.eq

theorem aeval_familyPrecomp (T : ∀ z, End ℂ (W z)) (q : ℂ[X])
    (L : ∀ z, W z →ₗ[ℂ] V) (z : Z) (F : W z) :
    aeval (familyPrecomp V T) q L z F = L z (aeval (T z) q F) := by
  have hp (n : ℕ) (y : W z) : (familyPrecomp V T ^ n) L z y = L z ((T z ^ n) y) := by
    induction n generalizing y with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ' (familyPrecomp V T), pow_succ (T z), End.mul_apply,
        familyPrecomp_apply, ih, End.mul_apply]
  induction q using _root_.Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hq, hr]
  | monomial n c =>
    simp only [aeval_monomial, End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply,
      LinearMap.smul_apply, hp, map_smul]

end Precomp

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  (hσ : σ.IsUnitary) (p : P.ComplexDual → P.ComplexDual)
  (V : Type a) [NormedAddCommGroup V] [NormedSpace ℂ V] (Q : ParabolicPair R)

local notation "I" => P.normalizedInductionSmooth σ
local notation "D" => evalDerivative σ p V
local notation "m" => Q.zeroLeviLieMap zeroLeviLieAlgebra

/-- Precomposition with the ambient Casimir minus the inducing split scalar. -/
def evalCentral : End ℂ (∀ t, I (p t) →ₗ[ℂ] V) :=
  familyPrecomp (W := fun t => ↥(I (p t))) V (fun t => indCentral hσ (p t))

/-- Precomposition with the Casimir of the zero Levi of `Q`. -/
def evalLeviCasimir : End ℂ (∀ t, I (p t) →ₗ[ℂ] V) :=
  familyPrecomp (W := fun t => ↥(I (p t))) V (fun t => indLeviCasimir hσ (p t) Q)

theorem evalCentral_commute_levi : Commute (evalCentral hσ p V) (evalLeviCasimir hσ p V Q) :=
  familyPrecomp_commute (W := fun t => ↥(I (p t))) (T := fun t => indCentral hσ (p t))
    (T' := fun t => indLeviCasimir hσ (p t) Q) (fun t => indCentral_commute_levi hσ (p t) Q)

theorem evalDerivative_apply (X : R.lieAlgebra) (L : ∀ t, I (p t) →ₗ[ℂ] V) (t : P.ComplexDual) (F : I (p t)) :
    D X L t F = L t (indDerivative σ (p t) X F) := rfl

theorem evalCentral_eq_sum (L : ∀ t, I (p t) →ₗ[ℂ] V) :
    evalCentral hσ p V L =
      (∑ i, D (R.regularTraceDual i) (D (R.regularTraceBasis i) L)) -
      familyMul _ (fun t => P.splitCasimirScalar (p t)) L := by
  funext t
  apply LinearMap.ext
  intro F
  change L t (indCentral hσ (p t) F) = _
  simp only [indCentral, indCasimir_eq_sum, LinearMap.sub_apply, LinearMap.smul_apply,
    End.one_apply, LinearMap.sum_apply, End.mul_apply, map_sub, map_sum, map_smul,
    Pi.sub_apply, Finset.sum_apply, evalDerivative_apply]
  rfl

theorem evalLeviCasimir_eq_sum (L : ∀ t, I (p t) →ₗ[ℂ] V) :
    evalLeviCasimir hσ p V Q L =
      ∑ i, D (m (Q.zeroLevi.regularTraceDual i)) (D (m (Q.zeroLevi.regularTraceBasis i)) L) := by
  funext t
  apply LinearMap.ext
  intro F
  change L t (indLeviCasimir hσ (p t) Q F) = _
  simp only [indLeviCasimir_eq_sum, LinearMap.sum_apply, End.mul_apply, map_sum,
    Finset.sum_apply, evalDerivative_apply]

variable {p V} {U₀ U : Set P.ComplexDual}

theorem evalCentral_mem (hp : Differentiable ℂ p) (L : ∀ t, I (p t) →ₗ[ℂ] V)
    (hL : L ∈ extendibleEvaluations p U₀ U V hσ) :
    evalCentral hσ p V L ∈ extendibleEvaluations p U₀ U V hσ := by
  rw [evalCentral_eq_sum]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => ?_)
    (entireStable_extendibleEvaluations hσ p U₀ U V _
      (P.differentiable_splitCasimirScalar.comp hp) L hL)
  exact derivative_mem_extendibleEvaluations hσ hp _
    (derivative_mem_extendibleEvaluations hσ hp _ hL)

theorem evalLeviCasimir_mem (hp : Differentiable ℂ p) (L : ∀ t, I (p t) →ₗ[ℂ] V)
    (hL : L ∈ extendibleEvaluations p U₀ U V hσ) :
    evalLeviCasimir hσ p V Q L ∈ extendibleEvaluations p U₀ U V hσ := by
  rw [evalLeviCasimir_eq_sum]
  refine Submodule.sum_mem _ fun _ _ => ?_
  exact derivative_mem_extendibleEvaluations hσ hp _
    (derivative_mem_extendibleEvaluations hσ hp _ hL)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
