import Langlands.Endoscopy.LieTrace.ConicDescentAlgebra
import Langlands.Endoscopy.LieTrace.ConicDescentFourier
import Langlands.Endoscopy.LieKernel.WeylExpChart
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # The inner actions in orthogonal sum coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicDescent
open Filter MeasureTheory Metric Set HarmonicAnalysis HarmonicAnalysis.Distribution
open HarmonicAnalysis.UnitConjugation ConicGerm LieAlgebra NormedSpace
open Hecke.TestFunction (pullback)
open scoped _root_.Topology

/-- A common additive structure for a Lie ring and a choice of norm. -/
class WithNorm (Y : Type) extends LieRing Y, NormedAddCommGroup Y

/-- Compatibility of the chosen norm with the Lie algebra's scalar action. -/
class WithScalars (F Y : Type) [NontriviallyNormedField F] [WithNorm Y] extends
    LieAlgebra F Y, NormedSpace F Y

variable {F : Type} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] {Y : Type} [WithNorm Y] [WithScalars F Y] [FiniteDimensional F Y]
    {P : Submodule F Y} {H : LieSubalgebra F Y}

scoped instance subNorm (H : LieSubalgebra F Y) : NormedAddCommGroup H :=
  inferInstanceAs (NormedAddCommGroup H.toSubmodule)
scoped instance subSpace (H : LieSubalgebra F Y) : NormedSpace F H :=
  inferInstanceAs (NormedSpace F H.toSubmodule)
scoped instance subUltra [IsUltrametricDist Y] (H : LieSubalgebra F Y) : IsUltrametricDist H :=
  inferInstanceAs (IsUltrametricDist H.toSubmodule)

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] in
private lemma restrictEquiv (P : Submodule F Y) (g : Y ≃ₗ⁅F⁆ Y) (h : ∀ x : P, g x ∈ P) :
    ∃ A : P ≃ₗ[F] P, ∀ x : P, (A x : Y) = g x := by
  let f := (g.toLinearEquiv.toLinearMap.comp P.subtype).codRestrict P (fun x => h x)
  exact ⟨LinearEquiv.ofInjectiveEndo f
    (fun _ _ he => Subtype.ext (g.injective (congrArg Subtype.val he))),fun _ => rfl⟩

omit [CharZero F] [IsUltrametricDist F] in
lemma blocks {β : LinearMap.BilinForm F Y} (hn : β.Nondegenerate)
    (hc : IsCompl P H.toSubmodule) (ho : ∀ x : P, ∀ y : H, β y x = 0)
    (g : Y ≃ₗ⁅F⁆ Y) (hi : ∀ y z, β (g y) (g z) = β y z) (h : ∀ y : H, g y ∈ H) :
    ∃ (A : P ≃L[F] P) (B : H ≃ₗ⁅F⁆ H), (∀ x : P, (A x : Y) = g x) ∧
      (∀ y : H, (B y : Y) = g y) := by
  obtain ⟨L,hL⟩ := restrictEquiv H.toSubmodule g h
  let B : H ≃ₗ⁅F⁆ H := { L with
    map_lie' := by
      intro x y
      apply Subtype.ext
      change (L (⁅x,y⁆ : H) : Y) = ⁅(L x : Y), (L y : Y)⁆
      rw [hL,hL,hL]
      exact g.map_lie x y }
  have hp (x : P) : g x ∈ P := by
    apply (show β.orthogonal H.toSubmodule ≤ P from (orth_eq hn hc ho).symm.le)
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy => ?_
    obtain ⟨w,hw⟩ := L.surjective ⟨y,hy⟩
    have he : g w = y := (hL w).symm.trans (congrArg Subtype.val hw)
    rw [← he,hi,ho]
  obtain ⟨A,hA⟩ := restrictEquiv P g hp
  exact ⟨A.toContinuousLinearEquiv,B,hA,hL⟩

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F Y] in
lemma exp_fixed {x s : Y} (hc : ⁅x,s⁆ = 0) (g : Y ≃ₗ⁅F⁆ Y)
    (hg : ∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) :
    g s = s := by
  apply (hg s).unique
  have h := hasSum_single (f := fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) s)) 0
    (by
      rintro (_ | n) hn
      · exact (hn rfl).elim
      rw [pow_succ,Module.End.mul_apply,show ad F Y x s = 0 from hc,map_zero,smul_zero])
  simpa using h

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F Y] in
private lemma powers (x y : H) (n : ℕ) :
    ↑((ad F H x ^ n) y) = (ad F Y (x : Y) ^ n) (y : Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
    rfl

omit [CharZero F] [IsUltrametricDist F] in
lemma exp_stable (x : H) (g : Y ≃ₗ⁅F⁆ Y)
    (hg : ∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y (x : Y) ^ n) y)) (g y)) :
    ∀ y : H, g y ∈ H := by
  intro y
  apply H.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto (hg y)
  filter_upwards with s
  apply H.toSubmodule.sum_mem
  intro n _
  rw [← powers]
  exact H.smul_mem _ (Subtype.property _)

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F Y] in
lemma exp_restrict (x : H) (g : Y ≃ₗ⁅F⁆ Y) (B : H ≃ₗ⁅F⁆ H) (he : ∀ y : H, (B y : Y) = g y)
    (hg : ∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y (x : Y) ^ n) y)) (g y)) :
    ∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F H x ^ n) y)) (B y) := by
  intro y
  unfold HasSum
  apply (Topology.IsInducing.subtypeVal.tendsto_nhds_iff).mpr
  rw [he]
  have ht := hg y
  unfold HasSum at ht
  convert ht using 1
  funext s
  change H.toSubmodule.subtype (∑ n ∈ s, (n.factorial : F)⁻¹ • ((ad F H x ^ n) y)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul]
  exact congrArg ((n.factorial : F)⁻¹ • ·) (powers x y n)

attribute [local instance 100] LieRing.ofAssociativeRing

def op (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    (Y : Type) [WithNorm Y] [WithScalars F Y] [FiniteDimensional F Y] : Y →L[F] Y →L[F] Y :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (ad F Y).toLinearMap).toContinuousLinearMap

lemma exp_eventually : ∀ᶠ x in 𝓝 (0 : Y), ∀ g : Y ≃ₗ⁅F⁆ Y,
    (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) →
    ∀ y, g y = exp (op F Y x) y := by
  have := FiniteDimensional.complete F Y
  have h := (op F Y).continuous.tendsto (0 : Y)
  rw [map_zero] at h
  filter_upwards [h (eball_mem_nhds _ (exponentialPositiveRadius F (Y →L[F] Y)))] with x hx
  intro g hg y
  apply (hg y).unique
  change HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • (((op F Y x).toLinearMap ^ n) y)) _
  let e := ContinuousLinearMap.apply F Y y
  simpa only [Function.comp_def, map_smul, e, ContinuousLinearMap.apply_apply,
    ← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using!
    (expSeries_hasSum_exp_of_mem_ball' (op F Y x) hx).map e e.continuous

lemma exp_norm {Z : Type} [NormedAddCommGroup Z] [NormedSpace F Z] [IsUltrametricDist Z]
    (S : Z ≃L[F] Y) : ∀ᶠ x in 𝓝 (0 : Y), ∀ z, ‖S.symm (exp (op F Y x) (S z))‖ = ‖z‖ := by
  have := FiniteDimensional.complete F Y
  let T := fun x => S.symm.toContinuousLinearMap.comp
    ((exp (op F Y x)).comp S.toContinuousLinearMap)
  have ht : ContinuousAt T 0 := continuousAt_const.clm_comp
    ((LieKernel.WeylExpChart.hasStrictFDerivAt_exp_comp (op F Y)).continuousAt.clm_comp
      continuousAt_const)
  have ht0 : T 0 = ContinuousLinearMap.id F Z := by ext; simp [T]
  filter_upwards [ht (ball_mem_nhds _ zero_lt_one)] with x hx
  rw [mem_preimage,mem_ball,dist_eq_norm,ht0] at hx
  intro z
  by_cases hz : z = 0
  · simp [hz]
  have hlt : ‖T x z - z‖ < ‖z‖ := by
    exact ((T x - ContinuousLinearMap.id F Z).le_opNorm z).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) hx)
  change ‖T x z‖ = ‖z‖
  rw [← sub_add_cancel (T x z) z,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,
    max_eq_right hlt.le]

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsUltrametricDist Y]
    [IsModuleTopology F Y] [MeasurableSpace P] [BorelSpace P] [ProperSpace P]
    {μ : Measure P} [μ.IsAddHaarMeasure] {D : Distribution Y} {R : Distribution H}
    {β : LinearMap.BilinForm F Y} {S : (P × H) ≃L[F] Y} {s : Y}

omit [CharZero F] [IsUltrametricDist F] [IsUltrametricDist Y] [IsModuleTopology F Y]
  [ProperSpace P] in
private lemma volume (hn : (β.restrict P).Nondegenerate) (g : Y ≃ₗ⁅F⁆ Y)
    (hi : ∀ y z, β (g y) (g z) = β y z) (A : P ≃L[F] P) (he : ∀ x : P, (A x : Y) = g x) :
    MeasurePreserving A μ μ := by
  let e := A.toLinearEquiv
  have hd := det_mul_self_of_preserves hn e (fun x y => by
    change β (A x) (A y) = β x y
    rw [he,he,hi])
  have hχ : distribHaarChar F (LinearEquiv.det e) = 1 := by
    have hχsq : distribHaarChar F (LinearEquiv.det e) * distribHaarChar F (LinearEquiv.det e) = 1 := by
      rw [← map_mul, hd, map_one]
    apply NNReal.eq
    have h : (distribHaarChar F (LinearEquiv.det e) : ℝ) *
        (distribHaarChar F (LinearEquiv.det e) : ℝ) = 1 := by exact_mod_cast hχsq
    exact (mul_self_inj_of_nonneg (distribHaarChar F _).coe_nonneg zero_le_one).mp (by simpa using h)
  refine ⟨A.continuous.measurable,?_⟩
  have : IsModuleTopology F P := isModuleTopologyOfFiniteDimensional
  change μ.map e = μ
  rw [map_linearEquiv_addHaar, hχ, inv_one, one_smul]

omit [CharZero F] [IsUltrametricDist F] [IsModuleTopology F Y]
  [ProperSpace P] [MeasurableSpace P] [BorelSpace P] [CompleteSpace F] [FiniteDimensional F Y]
  [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma scales (hS : ∀ z, S z = (z.1 : Y) + (z.2 : Y)) (g : Y ≃ₗ⁅F⁆ Y) (hg : g s = s)
    (A : P ≃L[F] P) (B : H ≃ₗ⁅F⁆ H) (ha : ∀ x : P, (A x : Y) = g x)
    (hb : ∀ y : H, (B y : Y) = g y) {c : ℂ} (h : ScalesOn D univ g c) :
    ScalesOn (pushforward (coord S s).symm D) univ (fun z => (A z.1,B z.2)) c := by
  intro f b _ _ he
  rw [pushforward_apply,pushforward_apply]
  apply h _ _ (subset_univ _) (subset_univ _)
  intro y
  obtain ⟨z,rfl⟩ := (coord S s).surjective y
  simp only [Hecke.TestFunction.pullback_apply,Homeomorph.symm_apply_apply,he]
  have he' : g (coord S s z) = coord S s (A z.1,B z.2) := by
    change g (s + S z) = s + S (A z.1,B z.2)
    rw [hS,hS,map_add,map_add,hg,ha,hb]
  rw [he',Homeomorph.symm_apply_apply]

lemma inner (hs : β.IsSymm) (hn : β.Nondegenerate) (hi : β.lieInvariant Y)
    (hc : IsCompl P H.toSubmodule) (ho : ∀ x : P, ∀ y : H, β y x = 0)
    (hS : ∀ z, S z = (z.1 : Y) + (z.2 : Y)) (hz : ∀ y : H, ⁅(y : Y),s⁆ = 0)
    (hD : InnerActions F (ScalesOn D univ))
    (hr : Boxes F μ (pushforward (coord S s).symm D) R) : InnerGerm F R := by
  have hp := restricted hs hn hc.symm (fun y x => (hs.eq _ _).trans (ho x y))
  let K := ballTest zero_lt_one (0 : P)
  constructor
  · obtain ⟨U,hU,hu⟩ := hr.symmetry K
    refine ⟨U,hU,?_⟩
    have ht : Tendsto (fun x : H => (x : Y)) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto _
    filter_upwards [ht.eventually hD.1,ht.eventually (inner_preserves hi),
      ht.eventually (exp_eventually (F := F)), ht.eventually (exp_norm (ContinuousLinearEquiv.refl F Y))]
      with x hx hx' he hn'
    obtain ⟨g,hg,hd⟩ := hx
    have hβ := hx' g hg
    obtain ⟨A,B,ha,hb⟩ := blocks hn hc ho g hβ (exp_stable x g hg)
    refine ⟨B,exp_restrict x g B hb hg,hu A B 1 (volume hp g hβ A ha) ?_
      (scales hS g (exp_fixed (hz x) g hg) A B ha hb hd)⟩
    intro p
    have e : ‖A p‖ = ‖p‖ := by
      change ‖(A p : Y)‖ = ‖(p : Y)‖
      rw [ha,he g hg]
      exact hn' p
    simp only [K,ballTest_apply,dist_zero_right,e]
  · intro h z w ht t
    obtain ⟨g,hg,c,hc',hd⟩ := hD.2 h z w (lift_triple ht) t
    have hβ := triple_preserves hi (lift_triple ht) t g hg
    obtain ⟨A,B,ha,hb⟩ := blocks hn hc ho g hβ (weight_stable ht t g hg)
    obtain ⟨U,hU,hu⟩ := hr.symmetry (pullback A.toHomeomorph K)
    have hgs : g s = s := by simpa using hg s 0 (by simp [hz h])
    refine ⟨B,?_,U,hU,c,hc',hu A B c (volume hp g hβ A ha) (fun _ => rfl)
      (scales hS g hgs A B ha hb hd)⟩
    intro y m hy
    apply Subtype.ext
    rw [hb,hg y m (congrArg Subtype.val hy)]
    rfl

end Langlands.Endoscopy.LieTrace.ConicDescent
