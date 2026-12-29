import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomial
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # Polynomial integration and Fourier inversion on a common finite block -/

noncomputable section
open Classical MeasureTheory
open scoped ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis Spectral Schwartz

universe u v w r s t

namespace PolynomialIntegration

/-- Extend the linear map on the span of the evaluation rows given by `g`.
The relation hypothesis ensures this map is well-defined. -/
private theorem interpolate {Z Y M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Finset Y) (a : Z → Y → ℂ) (g : Z → M)
    (h : ∀ c : Z →₀ ℂ, (∀ y ∈ A, ∑ z ∈ c.support, c z * a z y = 0) →
      ∑ z ∈ c.support, c z • g z = 0) :
    ∃ T : Y → M, ∀ z, g z = ∑ y ∈ A, a z y • T y := by
  let e (y : Y) : Y → ℂ := Pi.single y 1
  let row (z : Z) := ∑ y ∈ A, a z y • e y
  let p := Finsupp.linearCombination ℂ row
  let q := Finsupp.linearCombination ℂ g
  have hk : LinearMap.ker p ≤ LinearMap.ker q := by
    intro c hc
    apply LinearMap.mem_ker.mpr
    apply h c
    intro y hy
    have he (z : Z) : row z y = a z y := by
      simp [row, Finset.sum_apply, e, Pi.single_apply, hy]
    have hz := congrFun (LinearMap.mem_ker.mp hc) y
    simpa only [p, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, he, smul_eq_mul, Pi.zero_apply] using hz
  obtain ⟨F, hF⟩ := ((p.ker.liftQ q hk).comp p.quotKerEquivRange.symm.toLinearMap).exists_extend
  have hF' (c) : F (p c) = q c := by
    change (F.comp p.range.subtype) ⟨p c, LinearMap.mem_range_self p c⟩ = _
    rw [hF, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨fun y => F (e y), fun z => ?_⟩
  have hh := hF' (Finsupp.single z 1)
  simpa only [p, q, Finsupp.linearCombination_single, one_smul, row, map_sum, map_smul] using hh.symm

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Apply interpolation to the finite-rank operators. Relations can be checked
on vectors, before applying the algebraic integral. -/
theorem polynomial (P : InducedAction Λ G V) (dg : Measure G) [dg.IsHaarMeasure]
    (hP : P.CompactPolynomial) (C : Set G) (hC : IsCompact C) :
    ∃ A : Finset Λ, ∀ f : SchwartzBruhat G, Function.support f ⊆ C →
      ∃ T : Λ → finiteRankEnd V, ∀ z,
        P.integrated dg z f = ∑ y ∈ A, phase y z • T y := by
  obtain ⟨A, hA⟩ := hP C hC
  refine ⟨A, fun f hf => interpolate A (fun z y => phase y z) (fun z => P.integrated dg z f) ?_⟩
  intro c hc
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  let b (z : RealTorus Λ) : AlgebraicIntegral.finiteSupportSubmodule (V := V) dg :=
    ⟨Hecke.actionIntegrand (P.ρ z) (P.admissible z).1 f (P.origin z v),
      Hecke.actionIntegrand_finMeasSupp dg _ _ _ _⟩
  have hb : ∑ z ∈ c.support, c z • b z = 0 := by
    apply Subtype.ext
    apply SimpleFunc.ext
    intro d
    let ev : AlgebraicIntegral.finiteSupportSubmodule (V := V) dg →ₗ[ℂ] V :=
      { toFun := fun u => u.val d
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (∑ z ∈ c.support, c z • b z) = 0
    rw [map_sum]
    simp only [map_smul]
    change ∑ z ∈ c.support, c z • (f d • ((P.ρ z d).comp (P.origin z)) v) = 0
    by_cases hd : f d = 0
    · simp [hd]
    obtain ⟨R, hR⟩ := hA d (hf hd)
    simp only [hR, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y hy => ?_
    simp_rw [smul_comm (f d) (phase y _), smul_smul, ← mul_assoc]
    rw [← Finset.sum_smul, ← Finset.sum_mul, hc y hy, zero_mul, zero_smul]
  have hint := congrArg (AlgebraicIntegral.integralLinear dg) hb
  rw [map_sum, map_zero] at hint
  simp only [map_smul] at hint
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, Submodule.coe_zero, LinearMap.zero_apply]
  exact hint

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {a : Submodule ℝ B} {I : Type t} {D : I → WeightBlock.{v,w,r,s} Λ V a}

/-- The coefficient ranges fit together in one block. Lift them by a single
linear retraction and retain the finite expansion after compression. -/
theorem compress (P : InducedAction Λ G V) (dg : Measure G) [dg.IsHaarMeasure]
    (hP : P.CompactPolynomial) (hD : CoversFinite D) (f : SchwartzBruhat G) :
    ∃ (i : I) (A : Finset Λ) (R : Λ → V →ₗ[ℂ] (D i).H), ∀ z,
      (P.integrated dg z f).val = (D i).incl.comp (∑ y ∈ A, phase y z • R y) := by
  obtain ⟨A, hA⟩ := polynomial P dg hP (tsupport f) f.hasCompactSupport
  obtain ⟨T, hT⟩ := hA f (subset_tsupport f)
  let L (y : Λ) := (T y).val.range
  have hL : Module.Finite ℂ (⨆ y ∈ A, L y : Submodule ℂ V) :=
    Module.Finite.of_fg (Submodule.fg_biSup A L fun _ _ => Submodule.FG.of_finite)
  obtain ⟨i, hi⟩ := hD _ hL
  let j := (D i).incl
  have hj : LinearMap.ker j = ⊥ := LinearMap.ker_eq_bot.mpr (D i).inj
  refine ⟨i, A, fun y => j.leftInverse.comp (T y).val, fun z => ?_⟩
  rw [hT]
  apply LinearMap.ext
  intro v
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hm : (T y).val v ∈ LinearMap.range j :=
    hi ((le_iSup₂ (f := fun x (_ : x ∈ A) => L x) y hy) (LinearMap.mem_range_self _ v))
  obtain ⟨x, hx⟩ := hm
  rw [← hx, LinearMap.leftInverse_apply_of_inj hj]

theorem factors (P : InducedAction Λ G V) (dg : Measure G) [dg.IsHaarMeasure]
    (hP : P.CompactPolynomial) (hD : CoversFinite D) : P.Factors dg D := by
  intro f
  obtain ⟨i, A, R, hR⟩ := compress P dg hP hD f
  refine ⟨i, fun z => ∑ y ∈ A, phase y z • R y, hR, ?_⟩
  simp only [← LinearMap.lcomp_apply' (S := ℂ), map_sum, map_smul]
  exact continuous_finsetSum _ fun y _ => (phase_continuous y).smul continuous_const

omit [FiniteDimensional ℝ B] in
/-- Cyclically move the inclusion to the right, so the weight acts on its
specified finite block. -/
private theorem trace_block (P : InducedAction Λ G V) (dg : Measure G) [dg.IsHaarMeasure]
    {W : RealTorus Λ → Module.End ℂ V} (hW : HasBlockWeights D W)
    (f : SchwartzBruhat G) (z : RealTorus Λ) (i : I) (U : V →ₗ[ℂ] (D i).H)
    (hU : (P.integrated dg z f).val = (D i).incl.comp U) :
    P.weightedCharacter dg W z f = LinearMap.trace ℂ (D i).H
      (U.comp (D i).incl * ((D i).weight z).toLinearMap) := by
  let T := P.integrated dg z f
  change FiniteRankEnd.trace
    (⟨T.val.comp (W z), T.property.comp_right _⟩ : finiteRankEnd V) = _
  rw [FiniteRankEnd.trace_eq_of_factorization _ (U.comp (W z)) (D i).incl]
  · apply congrArg (LinearMap.trace ℂ (D i).H)
    apply LinearMap.ext
    intro x
    exact congrArg U (hW z i x)
  · change (P.integrated dg z f).val.comp (W z) = _
    rw [hU, LinearMap.comp_assoc]

private theorem phase_product (x y : Λ) (z : RealTorus Λ) :
    phase (x + y) z = phase x z * phase y z := by
  simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem eval_sum (A B : Finset Λ) (t : Λ → Λ → ℂ) (z : RealTorus Λ) :
    (∑ y ∈ A, ∑ x ∈ B, Finsupp.single (y + x) (t y x)).sum (fun y c => phase y z * c) =
      ∑ y ∈ A, ∑ x ∈ B, phase y z * (phase x z * t y x) := by
  let ev := Finsupp.linearCombination ℂ (fun y : Λ => phase y z)
  have hev (N : Λ →₀ ℂ) : N.sum (fun y c => phase y z * c) = ev N := by
    simp only [ev, Finsupp.linearCombination_apply, smul_eq_mul, mul_comm]
  rw [hev]
  simp only [ev, map_sum, Finsupp.linearCombination_single, smul_eq_mul, phase_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, mul_assoc]

omit [FiniteDimensional ℝ B] in
private theorem numerator (D : WeightBlock.{v,w,r,s} Λ V a) (A : Finset Λ)
    (R : Λ → V →ₗ[ℂ] D.H) :
    ∃ N : Λ →₀ ℂ, ∀ z, LinearMap.trace ℂ D.H
      ((∑ y ∈ A, phase y z • R y).comp D.incl * (D.weight z).toLinearMap) =
        (D.den z)⁻¹ * N.sum (fun y c => phase y z * c) := by
  let t (y x : Λ) := LinearMap.trace ℂ D.H ((R y).comp D.incl * (D.numerator x).toLinearMap)
  refine ⟨∑ y ∈ A, ∑ x ∈ D.numerator.support, Finsupp.single (y + x) (t y x), fun z => ?_⟩
  rw [eval_sum A D.numerator.support t z]
  simp only [WeightBlock.weight, Finsupp.sum, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_sum, ← LinearMap.lcomp_apply' (S := ℂ), map_sum, map_smul]
  rw [mul_smul_comm, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [Finset.mul_sum, mul_smul_comm, map_smul, map_sum, smul_eq_mul]
  rfl

/-- Finite sums of phases are smooth in the linear coordinates of every lift. -/
private theorem smooth_sum (N : Λ →₀ ℂ) :
    TorusSmooth (fun z => N.sum fun y c => phase y z * c) := by
  intro n e
  unfold Finsupp.sum
  apply ContDiff.sum
  intro y _
  apply ContDiff.mul _ contDiff_const
  simp only [phase_mk, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hr : ContDiff ℝ ∞ fun s : Fin n → ℝ => ∑ i, s i * e i y :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).mul contDiff_const
  have hc : ContDiff ℝ ∞ fun s : Fin n → ℝ => ((∑ i, s i * e i y : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hr
  exact (hc.mul contDiff_const).cexp

end PolynomialIntegration

open PolynomialIntegration

/-- Polynomiality on compact sets suffices for uniform compression and, with
pole-free prescribed block weights, smooth Fourier inversion of the trace. -/
theorem integratedPolynomial : IntegratedPolynomialStatement.{u,v,w,r,s,t} := by
  intro G _ _ _ _ _ _ _ _ E _ _ Λ V _ _ P dg _ hΛ hP
  refine ⟨polynomial P dg hP, ?_⟩
  intro B _ _ _ a I D hD
  refine ⟨factors P dg hP hD, ?_⟩
  intro W hW hden f
  let J := fun z => P.weightedCharacter dg W z f
  obtain ⟨i, A, R, hR⟩ := compress P dg hP hD f
  obtain ⟨N, hN⟩ := numerator (D i) A R
  have hJ (z) : J z = ((D i).den z)⁻¹ * (N.sum fun y c => phase y z * c) :=
    (trace_block P dg hW f z i _ (hR z)).trans (hN z)
  have hs : TorusSmooth J := by
    intro n e
    simp_rw [hJ]
    exact ((smooth_sum (D i).denominator n e).inv fun _ => hden i _).mul (smooth_sum N n e)
  refine ⟨⟨i, N, hJ⟩, hs, ?_⟩
  intro σ _ _
  obtain ⟨hsyn, hana, _⟩ := fourierSeries Λ hΛ σ
  obtain ⟨hr, he⟩ := hana J hs
  exact ⟨hr, (hsyn _ hr).1, congrFun he⟩

end Langlands.Stabilization.Local.WeightedPadic
