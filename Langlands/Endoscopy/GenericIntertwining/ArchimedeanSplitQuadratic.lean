import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamber
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitGrowth

/-! # Split quadratic scalar and its variation under unequal shifts -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace Langlands.RealReductive.ParabolicPair

variable (P : ParabolicPair R)

abbrev splitCasimirBasis := Module.finBasis ℝ P.splitPart

/-- The basis trace-dual to `splitCasimirBasis`, as a family of vectors. -/
def splitCasimirDual (i : Fin (Module.finrank ℝ P.splitPart)) : P.splitPart :=
  (P.exists_isTraceDual_of_linearForm (P.splitCasimirBasis.coord i)).choose

theorem splitCasimirDual_spec (i : Fin (Module.finrank ℝ P.splitPart)) (X : P.splitPart) :
    P.splitTraceForm (P.splitCasimirDual i) X = P.splitCasimirBasis.repr X i :=
  (P.exists_isTraceDual_of_linearForm (P.splitCasimirBasis.coord i)).choose_spec X

theorem sum_splitCasimirBasis (X : P.splitPart) :
    ∑ i, P.splitTraceForm (P.splitCasimirDual i) X • P.splitCasimirBasis i = X := by
  simp only [splitCasimirDual_spec]
  exact P.splitCasimirBasis.sum_repr X

private theorem splitTraceForm_symm (X Y : P.splitPart) :
    P.splitTraceForm X Y = P.splitTraceForm Y X := by
  rw [splitTraceForm_apply, splitTraceForm_apply, traceForm, traceForm,
    P.commute X X.property Y Y.property]

theorem sum_splitCasimirDual (X : P.splitPart) :
    ∑ i, P.splitTraceForm X (P.splitCasimirBasis i) • P.splitCasimirDual i = X := by
  have hinj : Function.Injective P.splitTraceForm := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Y hY
    by_contra hn
    have hp := P.traceForm_self_pos_of_mem Y.property
      (fun h => hn (Subtype.ext h))
    exact hp.ne' (DFunLike.congr_fun hY Y)
  apply hinj
  apply LinearMap.ext
  intro Y
  change P.splitTraceForm (∑ i, P.splitTraceForm X (P.splitCasimirBasis i) •
    P.splitCasimirDual i) Y = P.splitTraceForm X Y
  rw [map_sum, LinearMap.sum_apply]
  calc
    _ = P.splitTraceForm X (∑ i, P.splitTraceForm (P.splitCasimirDual i) Y •
          P.splitCasimirBasis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = _ := by rw [sum_splitCasimirBasis]

/-- The split quadratic contribution in the ordering with the positive nilradical on the left.
The first factor includes the correction by minus twice the half-sum of roots. -/
def splitCasimirScalar (ν : P.ComplexDual) : ℂ :=
  ∑ i, (ν (P.splitCasimirBasis i) - (P.rho (P.splitCasimirBasis i) : ℂ)) *
    (ν (P.splitCasimirDual i) + (P.rho (P.splitCasimirDual i) : ℂ))

theorem differentiable_splitCasimirScalar : Differentiable ℂ P.splitCasimirScalar := by
  unfold splitCasimirScalar
  refine Differentiable.fun_sum fun i _ => ?_
  exact ((P.complexDualEvalCLM _).differentiable.sub_const _).mul
    ((P.complexDualEvalCLM _).differentiable.add_const _)

/-- The complex parameter obtained by pairing with a real split element. -/
def splitTraceParameter (H : P.splitPart) : P.ComplexDual :=
  ComplexDual.ofReal P (P.splitTraceForm H)

private theorem sum_basis_eval (ν : P.ComplexDual) (H : P.splitPart) :
    ∑ i, ν (P.splitCasimirBasis i) * P.splitTraceParameter H (P.splitCasimirDual i) = ν H := by
  have h := congrArg (fun X : P.splitPart => ν X) (P.sum_splitCasimirBasis H)
  simp only [map_sum, map_smul] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  change ν (P.splitCasimirBasis i) * (P.splitTraceForm H (P.splitCasimirDual i) : ℂ) = _
  rw [P.splitTraceForm_symm H, mul_comm, Complex.real_smul]

private theorem sum_dual_eval (ν : P.ComplexDual) (H : P.splitPart) :
    ∑ i, P.splitTraceParameter H (P.splitCasimirBasis i) * ν (P.splitCasimirDual i) = ν H := by
  have h := congrArg (fun X : P.splitPart => ν X) (P.sum_splitCasimirDual H)
  simp only [map_sum, map_smul, Complex.real_smul] at h
  exact h

theorem splitCasimirScalar_difference (ν : P.ComplexDual) (H : P.splitPart) :
    P.splitCasimirScalar (ν + P.splitTraceParameter H) -
      P.splitCasimirScalar (ν - P.splitTraceParameter H) = 4 * ν H := by
  let η := P.splitTraceParameter H
  let r := ComplexDual.ofReal P P.rho
  let X := P.splitCasimirBasis
  let Y := P.splitCasimirDual
  unfold splitCasimirScalar
  rw [← Finset.sum_sub_distrib]
  calc
    _ = 2 * ((∑ i, ν (X i) * η (Y i)) - (∑ i, r (X i) * η (Y i)) +
        (∑ i, η (X i) * ν (Y i)) + (∑ i, η (X i) * r (Y i))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (ν (X i) + η (X i) - r (X i)) * (ν (Y i) + η (Y i) + r (Y i)) -
        (ν (X i) - η (X i) - r (X i)) * (ν (Y i) - η (Y i) + r (Y i)) = _
      ring
    _ = _ := by
      rw [P.sum_basis_eval ν H, P.sum_basis_eval r H, P.sum_dual_eval ν H, P.sum_dual_eval r H]
      ring

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {P Q : ParabolicPair R} (w : WeylLift P Q)

theorem parameter_splitTraceParameter (H : Q.splitPart) :
    w.parameter (P.splitTraceParameter (w.split H)) = Q.splitTraceParameter H := by
  apply DFunLike.ext
  intro X
  change (traceForm (w.split H : 𝔸) (w.split X : 𝔸) : ℂ) = (traceForm (H : 𝔸) X : ℂ)
  rw [w.split_eq_ad, R.traceForm_ad, inv_inv, ← w.split_symm_eq_ad, LinearEquiv.symm_apply_apply]

/-- Difference of the target and source split scalars for a coefficient of weight `c`. -/
def splitScalarDifference (δ : P.ComplexDual) (c : Q.ComplexDual) (ν : P.ComplexDual) : ℂ :=
  Q.splitCasimirScalar (w.parameter ν - c) - P.splitCasimirScalar (ν + δ)

theorem differentiable_splitScalarDifference (δ : P.ComplexDual) (c : Q.ComplexDual) :
    Differentiable ℂ (w.splitScalarDifference δ c) :=
  (Q.differentiable_splitCasimirScalar.comp (w.parameterEquiv.differentiable.sub_const c)).sub
    (P.differentiable_splitCasimirScalar.comp (differentiable_id.add_const δ))

theorem splitScalarDifference_nonconstant {δ : P.ComplexDual} {c : Q.ComplexDual}
    {H : Q.splitPart} (hne : c H ≠ -δ (w.split H)) :
    ∀ z, w.splitScalarDifference δ c ≠ fun _ => z := by
  intro z hz
  let η := P.splitTraceParameter (w.split H)
  have h : w.splitScalarDifference δ c η - w.splitScalarDifference δ c (-η) = 0 := by
    rw [hz, sub_self]
  have ep : w.parameter η = Q.splitTraceParameter H := w.parameter_splitTraceParameter H
  have en : w.parameter (-η) = -Q.splitTraceParameter H := (map_neg w.parameterEquiv η).trans
    (congrArg Neg.neg ep)
  unfold splitScalarDifference at h
  rw [ep, en, show Q.splitTraceParameter H - c = -c + Q.splitTraceParameter H by abel,
    show -Q.splitTraceParameter H - c = -c - Q.splitTraceParameter H by abel,
    add_comm η δ, show -η + δ = δ - η by abel, sub_sub_sub_comm,
    Q.splitCasimirScalar_difference, P.splitCasimirScalar_difference] at h
  change 4 * (-c H) - 4 * δ (w.split H) = 0 at h
  apply hne
  linear_combination -h / 4

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
