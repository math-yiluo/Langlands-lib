import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCasimirPolynomial

/-! # Meromorphic continuation for irreducible unitary inducing data -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module MeasureTheory _root_.Polynomial

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

theorem covariant_of_hasDerivAt_exp (R : RealReductiveGroup 𝔸 G)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ε : Representation ℂ G E)
    (d : R.lieAlgebra → End ℂ E)
    (h : ∀ (X : R.lieAlgebra) (e : E) (l : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => l (ε (R.exp (t • X)) e)) (l (d X e)) 0)
    (g : G) (X : R.lieAlgebra) (e : E) :
    d (R.adjoint g X) (ε g e) = ε g (d X e) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  have he (t : ℝ) : ε (R.exp (t • R.adjoint g X)) (ε g e) = ε g (ε (R.exp (t • X)) e) := by
    rw [← map_smul, R.exp_adjoint_apply, ← End.mul_apply, ← map_mul, inv_mul_cancel_right,
      map_mul, End.mul_apply]
  have h₁ := h (R.adjoint g X) (ε g e) l
  simp_rw [he] at h₁
  exact h₁.unique (h X e (l.comp (ε g)))

namespace WeylLift

section Moments

variable (P Q : ParabolicPair R) (j : ℕ)

local notation "E" => P.nilradicalCoeffSpace j
local notation "hE" => P.isTranslationSpace_nilradicalCoeffSpace j

/-- Restriction of left translation on the moment coefficients to the
target zero Levi. -/
def momentLeviAction : Representation ℂ Q.zeroLeviSubgroup (E) where
  toFun g := (hE).op g
  map_one' := LinearMap.ext fun e => (hE).op_one e
  map_mul' g k := LinearMap.ext fun e => (hE).op_mul g k e

theorem continuous_momentLeviAction (e : E) (l : (E) →ₗ[ℂ] ℂ) :
    Continuous fun g => l (momentLeviAction P Q j g e) :=
  l.continuous_of_finiteDimensional.comp (((hE).continuous_op_apply e).comp continuous_subtype_val)

theorem hasDerivAt_momentLeviAction (X : Q.zeroLevi.lieAlgebra) (e : E) (l : (E) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t : ℝ => l (momentLeviAction P Q j (Q.zeroLevi.exp (t • X)) e))
      (l (momentLeviDerivative P Q j X e)) 0 := by
  have h := (hE).hasDerivAt_op R (Q.zeroLeviLieMap zeroLeviLieAlgebra X) e l 1
  simp only [one_mul, IsTranslationSpace.op_one, ← map_smul, Q.exp_zeroLeviLieMap] at h
  exact h

theorem exists_monic_momentCasimir (τ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup)
    (hirr : τ.IsIrreducible) (hτ : τ.IsUnitary) :
    ∃ q : ℂ[X], q.Monic ∧
      aeval (smoothHomCasimir Q.zeroLevi τ (momentLeviDerivative P Q j)) q = 0 := by
  let d := ((hE).leftDerivative R).comp (Q.zeroLeviLieMap zeroLeviLieAlgebra).toLinearMap
  exact exists_monic_smoothHomCasimir Q.zeroLevi τ d (momentLeviAction P Q j)
    (covariant_of_hasDerivAt_exp Q.zeroLevi _ (momentLeviDerivative P Q j)
      (hasDerivAt_momentLeviAction P Q j)) (continuous_momentLeviAction P Q j) hirr hτ

end Moments

variable {P Q : ParabolicPair R} (w : WeylLift P Q)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

theorem act_isIrreducible (hirr : σ.IsIrreducible) : (w.act σ).IsIrreducible := by
  refine ⟨hirr.1, fun W hW h => hirr.2 W hW ?_⟩
  intro m
  obtain ⟨g, rfl⟩ := w.levi.surjective m
  exact h g

variable [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  [IsFiniteMeasureOnCompacts μ]

/-- Full split-parameter continuation of the unnormalized integral for
irreducible unitary inducing data, with the indicated quotient geometry. -/
def continuationOfIrreducible (hirr : σ.IsIrreducible) (hσ : σ.IsUnitary)
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives) :
    w.Continuation σ μ :=
  w.continuationOfSmoothCasimirs hσ hμ hw
    (exists_monic_smoothTraceCasimir P.zeroLevi σ hirr hσ)
    (fun j => exists_monic_momentCasimir P Q j (w.act σ) (w.act_isIrreducible hirr)
      (fun g => hσ (w.levi g)))

end WeylLift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
