import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferHeckeOperators
import Langlands.Representation.Smooth.Factorization.HeckeCommutativeFactorization

/-! # Differences of alternating Hecke traces -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open _root_.CategoryTheory Langlands.Global KottwitzUnramified LevelHecke
open ScalarExtensionFixedVectors

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {τ : AlgebraInvolution ℚ A} {Γ k : Type} [Group Γ] [Field k] [CharZero k]
  {p : ℕ} [Fact p.Prime]
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
  {U : CompactOpenLevel τ.FiniteAdelicPoints} {Kaway : Subgroup (τ.PrimeToPoints p)}
  (hs : U.subgroup.map (τ.finiteAdelicPointsSplit p
      (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p
      ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
  (f : LevelHeckeAlgebra ℚ Lp) (γ : Γ) (n : ℕ)

/-- A single double coset against the difference between the two commuting actions. -/
def cellTraceDifference (Y : Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ)
    (g : τ.FiniteAdelicPoints) : k :=
  (n : k) * LinearMap.trace k _ (heckeOperator Y.V.representation U U g ∘ₗ
      fixedGroupOperator Y U.subgroup γ) -
    LinearMap.trace k _ (heckeOperator Y.V.representation U U g ∘ₗ
      splitLocalHeckeAction Y.V.representation hs f)

/-- The alternating sum, with the same test and comparison operators in every degree. -/
def cellAlternatingTrace {N : ℕ}
    (Y : Fin N → Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ)
    (g : τ.FiniteAdelicPoints) : k :=
  ∑ i : Fin N, (-1 : k) ^ i.val * cellTraceDifference hs f γ n (Y i) g

omit [CharZero k] in
theorem fixedHeckeAction_doubleCoset_eq
    (Y : Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ)
    (U : CompactOpenLevel τ.FiniteAdelicPoints) (g : τ.FiniteAdelicPoints) :
    fixedHeckeAction Y U.subgroup (doubleCoset U g) = heckeOperator Y.V.representation U U g :=
  LinearMap.ext (doubleCoset_smul Y.V.representation U g)

private theorem single_local_trace
    (Y : Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ)
    (g : τ.FiniteAdelicPoints) :
    heckeLocalOperator hs Y.V.representation {g} (fun _ => (1 : ℚ)) f =
      heckeOperator Y.V.representation U U g ∘ₗ splitLocalHeckeAction Y.V.representation hs f := by
  unfold heckeLocalOperator
  rw [show levelHeckeCombination U k {g} (fun _ => (1 : ℚ)) = doubleCoset U g by
    simp [levelHeckeCombination]]
  rw [← fixedHeckeAction_doubleCoset_eq Y]
  rfl

/-- Extend a difference of raw traces to the complex numbers. -/
theorem cellTraceDifference_scalar [Algebra k ℂ]
    (Y : Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ) (hY : Y.V.IsAdmissible)
    (g : τ.FiniteAdelicPoints) :
    cellTraceDifference hs f γ n ((extendScalarsActionFunctor ℂ Γ).obj Y) g =
      algebraMap k ℂ (cellTraceDifference hs f γ n Y g) := by
  let _ : Module.Finite k (fixedVectors Y.V.representation U.subgroup) := hY.2 U.openSubgroup
  have hG := trace_fixedHeckeGroupOperator_baseChange (M := ℂ) Y U.subgroup
    (doubleCoset U g) γ
  rw [changeCoefficientRing_doubleCoset, fixedHeckeAction_doubleCoset_eq,
    fixedHeckeAction_doubleCoset_eq] at hG
  have hL : LinearMap.trace ℂ _ (heckeLocalOperator hs
        ((extendScalarsActionFunctor ℂ Γ).obj Y).V.representation {g} (fun _ => (1 : ℚ)) f) =
      algebraMap k ℂ (LinearMap.trace k _
        (heckeLocalOperator hs Y.V.representation {g} (fun _ => (1 : ℚ)) f)) :=
    trace_heckeLocalOperator_baseChange (L := ℂ) hs {g} (fun _ => (1 : ℚ)) f
      Y.V.representation Y.V.isSmooth
  rw [single_local_trace, single_local_trace] at hL
  unfold cellTraceDifference
  rw [map_sub, map_mul, map_natCast, hL]
  exact congrArg (fun z => (n : ℂ) * z - _) hG

variable {N : ℕ} (Y : Fin N → Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ)

theorem cellAlternatingTrace_scalar [Algebra k ℂ] (hY : ∀ i, (Y i).V.IsAdmissible)
    (g : τ.FiniteAdelicPoints) :
    cellAlternatingTrace hs f γ n (fun i => (extendScalarsActionFunctor ℂ Γ).obj (Y i)) g =
      algebraMap k ℂ (cellAlternatingTrace hs f γ n Y g) := by
  unfold cellAlternatingTrace
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [cellTraceDifference_scalar hs f γ n (Y i) (hY i), map_mul, map_pow, map_neg, map_one]

/-- Joint operator relations can be tested after taking alternating traces. -/
theorem cellAlternatingTrace_of_span {ι : Type} (g : ι → τ.FiniteAdelicPoints)
    (t : Finset ι) (x : ι) (b : ι → k)
    (hop : ∀ i, fixedHeckeAction (Y i) U.subgroup (doubleCoset U (g x)) =
      ∑ y ∈ t, b y • fixedHeckeAction (Y i) U.subgroup (doubleCoset U (g y)))
    (hz : ∀ y ∈ t, cellAlternatingTrace hs f γ n Y (g y) = 0) :
    cellAlternatingTrace hs f γ n Y (g x) = 0 := by
  have hd (i : Fin N) : cellTraceDifference hs f γ n (Y i) (g x) =
      ∑ y ∈ t, b y * cellTraceDifference hs f γ n (Y i) (g y) := by
    simp only [cellTraceDifference, ← fixedHeckeAction_doubleCoset_eq (Y i), hop i,
      ← Module.End.mul_eq_comp, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
      mul_sub,
      Finset.mul_sum, Finset.sum_sub_distrib, mul_left_comm (n : k)]
  calc
    _ = ∑ y ∈ t, b y * cellAlternatingTrace hs f γ n Y (g y) := by
      simp only [cellAlternatingTrace, hd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := Finset.sum_eq_zero fun y hy => by rw [hz y hy, mul_zero]

/-- Expand a finite test in raw differences, keeping the degree signs inside the sum. -/
theorem cellAlternatingTrace_combination {K : Type} [Field K] [Algebra K k]
    (s : Finset τ.FiniteAdelicPoints) (c : τ.FiniteAdelicPoints → K) :
    (n : k) * (∑ i : Fin N, (-1 : k) ^ i.val * LinearMap.trace k _
      (fixedHeckeAction (Y i) U.subgroup (levelHeckeCombination U k s c) *
        fixedGroupOperator (Y i) U.subgroup γ)) -
      (∑ i : Fin N, (-1 : k) ^ i.val * LinearMap.trace k _
        (fixedHeckeAction (Y i) U.subgroup (levelHeckeCombination U k s c) *
          splitLocalHeckeAction (Y i).V.representation hs f)) =
      ∑ g ∈ s, algebraMap K k (c g) * cellAlternatingTrace hs f γ n Y g := by
  simp only [fixedHeckeAction, trace_levelHeckeCombination, Finset.mul_sum,
    ← Finset.sum_sub_distrib, cellAlternatingTrace, cellTraceDifference]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← fixedHeckeAction_doubleCoset_eq (Y i), ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp]
  unfold fixedHeckeAction
  ring

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
