import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylHolomorphic
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesShiftProof
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Exhaustion of the split parameter space by shifts into absolute convergence -/

noncomputable section
set_option autoImplicit false

namespace Langlands

open RealReductive Shimura MeasureTheory Filter Set
open scoped _root_.InnerProductSpace
open private adOp_mapsTo_nilradical nilradical_eq_biSup from
  Langlands.Representation.RealReductive.ParabolicNilradicalTrace

universe u v

namespace RealReductive.ParabolicPair

/-- On an invariant subspace the trace of the commutator with the adjoint measures
the component of the adjoint going outside the subspace. -/
private theorem trace_commutator_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (A A' : Module.End ℝ E) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A' y⟫_ℝ)
    (hA : MapsTo A W W) (C : Module.End ℝ W)
    (hC : ∀ x : W, (C x : E) = A (A' x) - A' (A x))
    (hx : ∃ x : W, A' x ∉ W) : 0 < LinearMap.trace ℝ W C := by
  let B := A.restrict hA
  let D := LinearMap.adjoint B
  let L : W →ₗ[ℝ] E := A'.comp W.subtype - W.subtype.comp D
  have hcross (x y : W) : ⟪(y : E), A' x⟫_ℝ = ⟪y, D x⟫_ℝ := by
    rw [← hadj]
    exact (LinearMap.adjoint_inner_right B y x).symm
  have heq (x : W) : ⟪x, C x⟫_ℝ =
      ⟪x, (B * D) x⟫_ℝ - ⟪x, (D * B) x⟫_ℝ + ⟪L x, L x⟫_ℝ := by
    have h₁ : ⟪x, C x⟫_ℝ = ⟪A' x, A' x⟫_ℝ - ⟪B x, B x⟫_ℝ := by
      change ⟪(x : E), (C x : E)⟫_ℝ = _
      rw [hC, inner_sub_right, real_inner_comm (A (A' x)), hadj, ← hadj (x : E) (A x)]
      rfl
    have h₂ : ⟪x, (B * D) x⟫_ℝ = ⟪D x, D x⟫_ℝ := by
      rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    have h₃ : ⟪x, (D * B) x⟫_ℝ = ⟪B x, B x⟫_ℝ :=
      LinearMap.adjoint_inner_right B _ _
    have h₄ : ⟪L x, L x⟫_ℝ = ⟪A' x, A' x⟫_ℝ - ⟪D x, D x⟫_ℝ := by
      change ⟪A' x - (D x : E), A' x - (D x : E)⟫_ℝ = _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (D x : E),
        hcross]
      change _ - (_ - ⟪D x, D x⟫_ℝ) = _
      ring
    rw [h₁, h₂, h₃, h₄]
    ring
  let e := stdOrthonormalBasis ℝ W
  have hpos : 0 < ∑ i, ⟪L (e i), L (e i)⟫_ℝ := by
    apply Finset.sum_pos' (fun i _ => real_inner_self_nonneg)
    by_contra! hn
    have hzero : L = 0 := e.toBasis.ext fun i => by
      change L (e i) = 0
      exact not_ne_iff.mp (fun hi => (hn i (Finset.mem_univ _)).not_gt (real_inner_self_pos.mpr hi))
    obtain ⟨x, hx⟩ := hx
    apply hx
    have h := LinearMap.congr_fun hzero x
    change A' x - (D x : E) = 0 at h
    rw [sub_eq_zero.mp h]
    exact (D x).property
  rw [LinearMap.trace_eq_sum_inner C e]
  simp only [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← LinearMap.trace_eq_sum_inner, LinearMap.trace_mul_comm ℝ B D, sub_self, zero_add]
  exact hpos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R)

/-- The half-sum with multiplicities is strictly positive on the trace dual
of every positive restricted root of an arbitrary parabolic pair. -/
theorem rho_pos_of_positiveRoot {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots)
    {H : P.splitPart} (hH : P.IsTraceDual α H) : 0 < P.rho H := by
  obtain ⟨X, hX, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  let c := traceForm X (R.dagger X)
  have hc : 0 < c := by
    rw [show c = _ from traceForm_comm X (R.dagger X)]
    exact traceForm_dagger_self_pos hx
  have hZ : X * R.dagger X - R.dagger X * X ∈ P.leviLie := by
    simpa only [add_neg_cancel, P.rootSpace_zero_eq_leviLie] using
      P.lie_mem_rootSpace hX (P.dagger_mem_rootSpace hX)
  let Z : P.leviLieSubalgebra := ⟨_, hZ⟩
  have htrace (T : P.splitPart) : traceForm (Z : 𝔸) T = α T * c :=
    P.traceForm_commutator_dagger hX T
  have hproj : H = c⁻¹ • P.leviSplitProjection Z := by
    refine hH.unique fun T => ?_
    have hz := P.involutionTraceForm_sub_splitProj (Z : 𝔸) T.property
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ T.property, traceForm_sub_left,
      htrace] at hz
    have he : traceForm (P.leviSplitProjection Z : 𝔸) T = α T * c := by
      change traceForm (P.splitProj Z) T = α T * c
      linarith
    rw [Submodule.coe_smul, traceForm_smul_left, he, mul_comm, mul_assoc, mul_inv_cancel₀ hc.ne',
      mul_one]
  have hA : MapsTo (adOp X) P.nilradical P.nilradical := by
    rw [nilradical_eq_biSup P]
    apply P.adOp_mapsTo_biSup_rootSpace hX
    intro β hβ hne
    rw [Set.Finite.mem_toFinset] at hβ ⊢
    have hp : 0 < (α + β) P.regularElement := add_pos hα.2 hβ.2
    refine ⟨⟨fun he => ?_, hne⟩, hp⟩
    rw [he, LinearMap.zero_apply] at hp
    exact (lt_irrefl _ hp)
  have hout : ∃ x : P.nilradical, adOp (R.dagger X) x ∉ P.nilradical := by
    refine ⟨⟨X, P.rootSpace_le_nilradical hα hX⟩, fun hin => ?_⟩
    have hz : (Z : 𝔸) ∈ P.nilradical := by
      simpa only [adOp_apply, neg_sub] using P.nilradical.neg_mem hin
    have ht := P.traceForm_splitPart_nilradical P.regularElement.property hz
    rw [traceForm_comm, htrace] at ht
    exact (mul_pos hα.2 hc).ne ht.symm
  have ht : 0 < P.leviNilradicalTrace Z := by
    let core := traceInnerProductCore R.dagger R.dagger_isPositive
    let := core.toNormedAddCommGroup
    let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
    refine trace_commutator_pos P.nilradical (adOp X) (adOp (R.dagger X)) ?_ hA
      ((adOp (Z : 𝔸)).restrict (adOp_mapsTo_nilradical P Z)) ?_ hout
    · intro Y T
      change involutionTraceForm R.dagger (adOp X Y) T =
        involutionTraceForm R.dagger Y (adOp (R.dagger X) T)
      simp only [adOp_apply, map_sub, LinearMap.sub_apply]
      rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right]
    · intro x
      exact LinearMap.congr_fun (adOp_commutator X (R.dagger X)) x
  rw [P.leviNilradicalTrace_eq] at ht
  rw [hproj, map_smul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hc) (by linarith)

/-- The shift furnished by the even power of the nilradical determinant. -/
def determinantShift (j : ℕ) : P.ComplexDual :=
  ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho)

@[simp] theorem determinantShift_zero : P.determinantShift 0 = 0 := by
  apply DFunLike.ext
  intro H
  change (↑(((4 * 0 : ℕ) : ℝ) * P.rho H) : ℂ) = 0
  simp

theorem determinantShift_eq_smul (j : ℕ) :
    P.determinantShift j = (j : ℝ) • P.determinantShift 1 := by
  apply DFunLike.ext
  intro H
  let ev := (P.complexDualEvalCLM H).restrictScalars ℝ
  change ev (P.determinantShift j) = ev ((j : ℝ) • P.determinantShift 1)
  rw [map_smul, Complex.real_smul]
  change (↑(((4 * j : ℕ) : ℝ) * P.rho H) : ℂ) =
    ↑(j : ℝ) * (↑(((4 * 1 : ℕ) : ℝ) * P.rho H) : ℂ)
  push_cast
  ring

theorem eventually_add_determinantShift (ν : P.ComplexDual) (c : ℝ) :
    ∀ᶠ j in atTop, ν + P.determinantShift j ∈ P.positiveConeTranslate c := by
  refine (eventually_all_finite P.positiveRoots_finite).mpr fun α hα => ?_
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  have hρ := P.rho_pos_of_positiveRoot hα hH
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - (ν H).re) / P.rho H)
  filter_upwards [eventually_ge_atTop N] with j hj T hT
  rw [hT.unique hH]
  change c < (ν H + (↑(((4 * j : ℕ) : ℝ) * P.rho H) : ℂ)).re
  rw [Complex.add_re, Complex.ofReal_re]
  rw [div_lt_iff₀ hρ] at hN
  have hle : (N : ℝ) ≤ ((4 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * j)
  linarith [mul_le_mul_of_nonneg_right hle hρ.le]

end RealReductive.ParabolicPair

namespace Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open LinearLieGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q) [MeasurableSpace w.domain]
  {μ : Measure w.domain}

theorem convex_integrable_weight [BorelSpace w.domain] :
    Convex ℝ {ν | Integrable (w.weight ν) μ} := by
  intro ν hν τ hτ a b ha hb hab
  have hm (s : P.ComplexDual) : Continuous (w.weight s) := by
    have h := (show P.splitPart →ₗ[ℝ] ℂ from s).continuous_of_finiteDimensional
    exact ((Complex.continuous_re.comp (h.comp w.continuous_height)).neg.sub
      (P.rho.continuous_of_finiteDimensional.comp w.continuous_height)).rexp
  have hi := (hν.const_mul a).add (hτ.const_mul b)
  refine hi.mono' (hm _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  let ev := Complex.reLm.comp ((P.complexDualEvalCLM (w.height z)).restrictScalars ℝ).toLinearMap
  let r := P.rho (w.height z)
  change ‖Real.exp (-ev (a • ν + b • τ) - r)‖ ≤
    a * Real.exp (-ev ν - r) + b * Real.exp (-ev τ - r)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, map_add, map_smul, map_smul]
  have he : -(a • ev ν + b • ev τ) - r = a • (-ev ν - r) + b • (-ev τ - r) := by
    simp only [smul_eq_mul]
    linear_combination r * hab
  rw [he]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Parameters for which the given shift is inside the open region of absolute convergence. -/
def shiftedRegion (μ : Measure w.domain) (j : ℕ) : Set P.ComplexDual :=
  (fun ν => ν + P.determinantShift j) ⁻¹' interior {ν | Integrable (w.weight ν) μ}

@[simp] theorem shiftedRegion_zero (μ : Measure w.domain) :
    w.shiftedRegion μ 0 = interior {ν | Integrable (w.weight ν) μ} := by
  simp [shiftedRegion]

theorem isOpen_shiftedRegion (μ : Measure w.domain) (j : ℕ) :
    IsOpen (w.shiftedRegion μ j) :=
  isOpen_interior.preimage (continuous_id.add continuous_const)

theorem convex_shiftedRegion [BorelSpace w.domain] (μ : Measure w.domain) (j : ℕ) :
    Convex ℝ (w.shiftedRegion μ j) := by
  intro ν hν τ hτ a b ha hb hab
  have h := (w.convex_integrable_weight (μ := μ)).interior
    (show ν + P.determinantShift j ∈ _ from hν)
    (show τ + P.determinantShift j ∈ _ from hτ) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h
  exact h

theorem eventually_mem_shiftedRegion [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives) (ν : P.ComplexDual) :
    ∀ᶠ j in atTop, ν ∈ w.shiftedRegion μ j := by
  obtain ⟨c, hc⟩ := w.exists_integrable_weight hμ hw
  refine (P.eventually_add_determinantShift ν c).mono fun j hj => ?_
  exact interior_maximal (fun t ht => hc t ht) (P.isOpen_positiveConeTranslate c) hj

theorem monotone_shiftedRegion [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives) :
    Monotone (w.shiftedRegion μ) := by
  intro i j hij ν hi
  obtain ⟨k, hk, hjk⟩ := ((w.eventually_mem_shiftedRegion hμ hw ν).and
    (eventually_gt_atTop j)).exists
  have h₁ : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h₂ : (j : ℝ) < k := by exact_mod_cast hjk
  have h₃ := sub_pos.mpr (h₁.trans_lt h₂)
  let a : ℝ := (k - (j : ℝ)) / (k - (i : ℝ))
  let b : ℝ := (j - (i : ℝ)) / (k - (i : ℝ))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂.le) h₃.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h₁) h₃.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, sub_add_sub_cancel, div_self h₃.ne']
  have hc : a * i + b * k = j := by
    dsimp only [a, b]
    field_simp
    ring
  have hv := (w.convex_integrable_weight (μ := μ)).interior
    (show ν + P.determinantShift i ∈ _ from hi)
    (show ν + P.determinantShift k ∈ _ from hk) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
    P.determinantShift_eq_smul i, P.determinantShift_eq_smul k, smul_smul,
    smul_smul, ← add_smul, hc, ← P.determinantShift_eq_smul] at hv
  exact hv

end Endoscopy.GenericIntertwining.SmoothModel.WeylLift

end Langlands
