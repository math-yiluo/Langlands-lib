import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMeromorphicCoefficients
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-! # Elimination of the exceptional split weight by contraction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.RealReductive.ParabolicPair Module MeasureTheory Filter
open scoped _root_.Topology
open private tendsto_nilradicalLeviConj_regular from
  Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

universe u v b

private theorem mem_of_stable_of_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : End ℂ V) (S : Submodule ℂ V)
    (hs : ∀ x ∈ S, T x ∈ S) (hk : ∀ n : ℕ, ∀ x, (T ^ n) x = 0 → x ∈ S)
    {x : V} (hx : T x ∈ S) : x ∈ S := by
  let A : End ℂ S := T.restrict (fun x hx => hs x hx)
  have he (m : ℕ) (y : S) : ((A ^ m) y : V) = (T ^ m) y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact congrArg T ih
  obtain ⟨n, hn⟩ := eventually_atTop.mp (LinearMap.eventually_iInf_range_pow_eq A)
  let z : S := ⟨T x, hx⟩
  have hz : (A ^ n) z ∈ LinearMap.range (A ^ (n + 1)) := by
    rw [← hn _ (Nat.le_succ n), hn n le_rfl]
    exact ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := hz
  have hd := congrArg (fun z : S => (z : V)) hy
  change ((A ^ (n + 1)) y : V) = ((A ^ n) z : V) at hd
  rw [he, he] at hd
  have hd' : (T ^ (n + 1)) (x - y) = 0 := by
    rw [map_sub, hd, pow_succ, Module.End.mul_apply]
    exact sub_self _
  simpa only [sub_add_cancel] using S.add_mem (hk _ _ hd') y.property

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q) {j : ℕ}

local notation "E" => P.nilradicalCoeffSpace j
local notation "δ" => P.determinantShift j
local notation "H" => Q.regularElement
local notation "N" => Q.nilradicalSubgroup
local notation "d" => IsTranslationSpace.leftDerivative (P.isTranslationSpace_nilradicalCoeffSpace j) R

private theorem coeff_split (e : E) (g : G) (X : P.splitPart) :
    e.val (g * (P.splitPartExp X : G)) = Complex.exp (δ X) * e.val g := by
  let s : P.inducingSubgroup :=
    ⟨P.splitPartExp X, P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).property⟩
  have he : P.inducingLevi s = P.splitPartExp X :=
    Subtype.ext (P.inducingLevi_eq (P.splitPartExp X).property
      P.nilradicalSubgroup.one_mem (mul_one _))
  have h := P.isRightCovariant_of_mem_nilradicalCoeffSpace e.property g s
  rw [he, P.splitCoord_splitPartExp] at h
  exact h

private theorem split_move (X : Q.splitPart) :
    (Q.splitPartExp X : G) * w.rep = w.rep * (P.splitPartExp (w.split X) : G) := by
  have h := w.conjA X
  rw [P.coverA_id, Q.coverA_id] at h
  rw [P.coe_splitPartExp, Q.coe_splitPartExp, h]
  group

/-- The shifted infinitesimal action whose kernel corresponds to the exceptional
weight `-wδ` on the regular split direction. -/
def exceptionalOperator (j : ℕ) : End ℂ (P.nilradicalCoeffSpace j) :=
  (P.isTranslationSpace_nilradicalCoeffSpace j).leftDerivative R Q.regularLie +
    P.determinantShift j (w.split H) • 1

private def flowValue (e : E) (n : N) (t : ℝ) : ℂ :=
  e.val ((Q.nilradicalLeviConj (Q.splitPartExp (t • H))⁻¹ n : G) * w.rep)

private theorem flowValue_eq (e : E) (n : N) (t : ℝ) :
    w.flowValue e n t = Complex.exp ((t : ℂ) * δ (w.split H)) *
      e.val ((R.exp (t • Q.regularLie))⁻¹ * ((n : G) * w.rep)) := by
  have ha : (Q.splitPartExp (t • H) : G) = R.exp (t • Q.regularLie) := rfl
  have hb : (Q.nilradicalLeviConj (Q.splitPartExp (t • H))⁻¹ n : G) * w.rep =
      ((R.exp (t • Q.regularLie))⁻¹ * ((n : G) * w.rep)) *
        (P.splitPartExp (w.split (t • H)) : G) := by
    rw [← ha, Q.coe_nilradicalLeviConj, Subgroup.coe_inv, inv_inv,
      mul_assoc _ (Q.splitPartExp (t • H) : G), split_move]
    simp only [mul_assoc]
  rw [flowValue, hb, coeff_split, map_smul, map_smul, Complex.real_smul]

private theorem flowValue_deriv (e : E) (n : N) (t : ℝ) :
    HasDerivAt (w.flowValue e n) (w.flowValue (w.exceptionalOperator j e) n t) t := by
  let c := δ (w.split H)
  let g := (n : G) * w.rep
  let f (v : E) (s : ℝ) := v.val ((R.exp (s • Q.regularLie))⁻¹ * g)
  have hf : HasDerivAt (f e) (f (d Q.regularLie e) t) t := by
    let D := (LinearMap.proj g : (G → ℂ) →ₗ[ℂ] ℂ).comp (P.nilradicalCoeffSpace j).subtype
    have hd := (P.isTranslationSpace_nilradicalCoeffSpace j).hasDerivAt_op R Q.regularLie e D
      (R.exp (t • Q.regularLie))
    have h' : HasDerivAt (fun s : ℝ => f e (t + s)) (f (d Q.regularLie e) t) 0 := by
      simp only [f, R.exp_add_smul]
      exact hd
    have h'' := h'.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def, one_smul, show ∀ s : ℝ, t + (s - t) = s by
      intro s; abel] using! h''
  have hc := (((hasDerivAt_id' t).ofReal_comp.mul_const c).cexp).mul hf
  simp only [one_mul, Complex.ofReal_one] at hc
  rw [show w.flowValue e n = fun s : ℝ => Complex.exp ((s : ℂ) * c) * f e s
    from funext (w.flowValue_eq e n), flowValue_eq]
  convert hc using 1
  change Complex.exp ((t : ℂ) * c) * (f (d Q.regularLie e) t + c * f e t) = _
  ring

private theorem flowValue_limit (e : E) (n : N) :
    Tendsto (fun m : ℕ => w.flowValue e n m) atTop (𝓝 (e.val w.rep)) := by
  have hp (m : ℕ) : Q.splitPartExp ((m : ℝ) • H) = Q.splitPartExp H ^ m := by
    induction m with
    | zero => simp [Q.splitPartExp_zero]
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, Q.splitPartExp_add, ih, pow_succ]
  have ht : Tendsto (fun m : ℕ => Q.nilradicalLeviConj ((Q.splitPartExp H ^ m)⁻¹) n)
      atTop (𝓝 1) := tendsto_nilradicalLeviConj_regular Q n
  have hv := ((continuous_subtype_val.tendsto _).comp ht).mul
    (tendsto_const_nhds (x := w.rep))
  simpa only [flowValue, hp, Function.comp_def, Subgroup.coe_one, one_mul] using!
    (P.continuous_of_mem_nilradicalCoeffSpace e.property).continuousAt.tendsto.comp hv

private theorem constant_of_exceptionalOperator (e : E)
    (h : ∀ n : N, (w.exceptionalOperator j e).val ((n : G) * w.rep) =
      (w.exceptionalOperator j e).val w.rep) :
    ∀ n : N, e.val ((n : G) * w.rep) = e.val w.rep := by
  intro n
  let f : ℝ → ℂ := fun t => w.flowValue e n t - w.flowValue e 1 t
  have hf (t) : HasDerivAt f 0 t := by
    have hd := (w.flowValue_deriv e n t).sub (w.flowValue_deriv e 1 t)
    simpa only [flowValue, h, sub_self] using! hd
  have hc (m : ℕ) : f m = f 0 := is_const_of_deriv_eq_zero
    (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) _ _
  have ht : Tendsto (fun m : ℕ => f m) atTop (𝓝 (f 0)) := by
    simp only [hc]
    exact tendsto_const_nhds
  have hz := tendsto_nhds_unique ht ((w.flowValue_limit e n).sub (w.flowValue_limit e 1))
  simpa only [f, flowValue_eq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    zero_smul, R.exp_zero, inv_one, Subgroup.coe_one, sub_self, sub_eq_zero] using hz

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  [IsFiniteMeasureOnCompacts μ] (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)
  (hw : w.HasOppositeRepresentatives)

include hw in
theorem mem_meromorphicCoeffs_of_exceptional {e : E}
    (he : d (Q.splitLieMap H) e - (- (δ (w.split H) : ℂ)) • e ∈ w.meromorphicCoeffs hσ hμ j) :
    e ∈ w.meromorphicCoeffs hσ hμ j := by
  let T := w.exceptionalOperator j
  let S := w.meromorphicCoeffs hσ hμ j
  have hs (v) (hv : v ∈ S) : T v ∈ S :=
    S.add_mem (w.split_mem_meromorphicCoeffs hσ hμ hv H) (S.smul_mem (δ (w.split H)) hv)
  have hk (m : ℕ) (v : E) (hv : (T ^ m) v = 0) :
      ∀ n : N, v.val ((n : G) * w.rep) = v.val w.rep := by
    induction m generalizing v with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hv
      subst v
      exact fun _ => rfl
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply] at hv
      exact w.constant_of_exceptionalOperator v (ih _ hv)
  have hneg : (- (δ (w.split H) : ℂ)) • e = -(δ (w.split H) • e) := by
    apply Subtype.ext
    funext g
    exact neg_mul (δ (w.split H)) (e.val g)
  rw [hneg, sub_neg_eq_add] at he
  refine mem_of_stable_of_pow T S hs (fun m v hv => ?_) (x := e) he
  apply w.constant_mem_meromorphicCoeffs hσ hμ hw
  intro n
  have hn : (n : G) ∈ N := by rw [← Q.coverN_id]; exact n.property
  exact hk m v hv ⟨_, Q.nilradicalSubgroup.inv_mem hn⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
