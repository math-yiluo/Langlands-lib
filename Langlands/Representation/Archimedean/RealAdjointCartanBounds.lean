import Langlands.Representation.Archimedean.RealAdjointDirectionalBound

/-! # Uniform estimates from individual regular centralizers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function LieAlgebra Module NormedSpace Set
open scoped Topology
open Langlands.Algebra Langlands.Geometry.Manifold

namespace Langlands.Archimedean

open private map_exp_apply_of_intertwines exp_apply_eigenvector from
  Langlands.Algebra.RealAdjointDisplacementInverse

universe u

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

/-- The restriction to each regular centralizer is bounded above near zero.
Both the neighborhood and the bound may depend on the regular element. -/
def HasRealAdjointCartanBounds (f : L → ℝ) : Prop :=
  ∀ x : L, IsRegular ℝ x → ∃ M : ℝ, ∀ᶠ y in 𝓝 (0 : L), ⁅x, y⁆ = 0 → f y ≤ M

private theorem parameterProduct_center {d : ℕ} (b : Fin d → L) (q : Fin d → ℝ)
    {z : L} (hz : z ∈ center ℝ L) : adjointParameterProduct b q z = z := by
  induction d with
  | zero => simp [adjointParameterProduct, one_apply_eq_self]
  | succ d ih =>
    rw [adjointParameterProduct, mul_apply_eq_comp, ih]
    have he : (q 0 • continuousRealLieAdjoint (b 0)) z = (0 : ℝ) • z := by
      rw [smul_apply, continuousRealLieAdjoint_apply, show ⁅b 0,z⁆ = 0 from hz _, smul_zero, zero_smul]
    rw [exp_apply_eigenvector he, Real.exp_zero, one_smul]

section Centralizer
variable {s : L}
local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "s₀" => (Subtype.mk s (lie_self s) : Z)

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance (priority := 1100) : PseudoMetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toPseudoMetricSpace
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace
private local instance : CompleteSpace Z := FiniteDimensional.complete ℝ Z

private theorem IsRealAdjointFlowInvariant.restrictCentralizer {f : L → ℝ}
    (hf : IsRealAdjointFlowInvariant f) : IsRealAdjointFlowInvariant (fun z : Z => f z) := by
  intro b t x
  let j := realAdjointCentralizerInclusion s
  have he := map_exp_apply_of_intertwines j (t • continuousRealLieAdjoint b)
    (t • continuousRealLieAdjoint (b : L)) (fun y => by
      rw [smul_apply, map_smul, smul_apply]
      rfl) x
  change f (j _) = _
  rw [he]
  exact hf _ _ _

private theorem HasRealAdjointCartanBounds.restrictCentralizer (hs : (ad ℝ L s).IsSemisimple)
    {f : L → ℝ} (hb : HasRealAdjointCartanBounds f) : HasRealAdjointCartanBounds (fun z : Z => f z) := by
  intro x hx
  let j := realAdjointCentralizerInclusion s
  let T (t : ℝ) := adjointTransverseDeterminant s (s₀ + t • x)
  have ht : Continuous T := (contDiff_adjointTransverseDeterminant s).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have ht0 : T 0 ≠ 0 := by
    simp only [T, zero_smul, add_zero]
    exact adjointTransverseDeterminant_ne_zero_of_isUnit (isUnit_adjointCentralizerTransverseAction_self hs)
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, T t ≠ 0 :=
    (ht.continuousAt.eventually_ne ht0).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htT, ht'⟩ := (hne.and self_mem_nhdsWithin).exists
  have ht' : t ≠ 0 := ht'
  have hs₀ : s₀ ∈ center ℝ Z := by
    intro y
    apply Subtype.ext
    change ⁅(y : L), s⁆ = 0
    rw [← lie_skew, show ⁅s, (y : L)⁆ = 0 from y.2, neg_zero]
  have hreg : IsRegular ℝ (j (s₀ + t • x)) := by
    change IsRegular ℝ ((s₀ + t • x : Z) : L)
    rw [← realAdjointDiscriminant_ne_zero_iff, realAdjointDiscriminant_adjointCentralizer hs,
      realAdjointDiscriminant_add_center hs₀, realAdjointDiscriminant_smul]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr ht'))
      ((realAdjointDiscriminant_ne_zero_iff x).mpr hx)) (abs_ne_zero.mpr htT)
  obtain ⟨M, hM⟩ := hb _ hreg
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.tendsto 0
  refine ⟨M, ?_⟩
  filter_upwards [hj.eventually hM] with y hy hxy
  apply hy
  change ⁅((s₀ + t • x : Z) : L), (y : L)⁆ = 0
  have h : ⁅s₀ + t • x, y⁆ = 0 := by
    rw [add_lie, smul_lie, hxy, smul_zero, add_zero]
    exact Subtype.ext y.2
  exact congrArg Subtype.val h

set_option maxHeartbeats 1500000 in
private theorem directionalBound_of_centralizer (hs : (ad ℝ L s).IsSemisimple)
    (z : Z) (hz : IsUnit (adjointCentralizerTransverseAction s (s₀ + z)))
    {f : L → ℝ} (hf : IsRealAdjointFlowInvariant f)
    (hb : ∃ M : ℝ, ∀ᶠ x : Z in 𝓝 (0 : Z), IsRegular ℝ x → f x ≤ M) :
    HasRealAdjointDirectionalBound f (s + realAdjointCentralizerInclusion s z) := by
  let b := realAdjointCentralizerDirections s
  let j := realAdjointCentralizerInclusion s
  let J := realAdjointCentralizerSliceEquiv s hs z hz
  obtain ⟨e, he0, _, heq, _, _⟩ := exists_realAdjointAffineSlice_chart b s j z J
    isOpen_univ (mem_univ _) (realAdjointCentralizerSliceEquiv_apply s hs z hz)
  let y := s + j z
  have hez : e (0,z) = y := by
    rw [heq he0]
    simp [realAdjointAffineSlice, y, j, one_apply_eq_self]
  have hyt : y ∈ e.target := hez ▸ e.map_source he0
  obtain ⟨R, hR⟩ := j.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let v (p : L × ℝ × L) := R p.2.2 + p.2.1 • (s₀ + (e.symm p.1).2)
  have hv : ContinuousAt v (y, (0 : ℝ), (0 : L)) := by
    have he : ContinuousAt (e.symm ∘ Prod.fst) (y, (0 : ℝ), (0 : L)) :=
      ContinuousAt.comp (f := Prod.fst) (e.continuousAt_symm hyt) continuousAt_fst
    exact (R.continuous_of_finiteDimensional.continuousAt.comp continuousAt_snd.snd).add
      (continuousAt_snd.fst.smul (continuousAt_const.add he.snd))
  have ht : Tendsto v (𝓝 (y, (0 : ℝ), (0 : L))) (𝓝 0) := by
    have h0 : v (y, 0, 0) = 0 := by simp [v]
    exact h0 ▸ hv.tendsto
  obtain ⟨M, hM⟩ := hb
  refine ⟨M, ?_⟩
  have hpt : ∀ᶠ p in 𝓝 (y, (0 : ℝ), (0 : L)), p.1 ∈ e.target :=
    continuousAt_fst (e.open_target.mem_nhds hyt)
  filter_upwards [hpt, ht.eventually hM] with p hp hvp hc hreg
  let q := e.symm p.1
  let A := adjointParameterProduct b q.1
  have he : A (s + j q.2) = p.1 := (heq (e.map_target hp)).symm.trans (e.right_inv hp)
  have hR' : j (R p.2.2) = p.2.2 := by
    let w : Z := ⟨p.2.2, hc s⟩
    have hw : R (j w) = w := LinearMap.congr_fun hR w
    exact congrArg j hw
  have he' : A (j (v p)) = p.2.2 + p.2.1 • p.1 := by
    unfold v
    rw [map_add, map_smul, map_add, hR', map_add, map_smul,
      show A p.2.2 = p.2.2 from parameterProduct_center b q.1 hc]
    exact congrArg (fun a => p.2.2 + p.2.1 • a) he
  have hr : IsRegular ℝ (v p) := by
    rw [← he', ← realAdjointDiscriminant_ne_zero_iff] at hreg
    change realAdjointDiscriminant (adjointParameterProduct b q.1 (v p : L)) ≠ 0 at hreg
    rw [← realAdjointParameterLieEquiv_apply, realAdjointDiscriminant_lieEquiv,
      realAdjointDiscriminant_adjointCentralizer hs] at hreg
    exact (realAdjointDiscriminant_ne_zero_iff _).mp (left_ne_zero_of_mul hreg)
  rw [← he', show f (A (j (v p))) = f (j (v p)) from hf.parameterProduct b q.1 _]
  exact hvp hr

end Centralizer

set_option maxHeartbeats 1300000 in
/-- Bounds near zero on individual regular centralizers give a common bound
near zero on all regular elements of a real Lie algebra with central radical. -/
theorem IsRealAdjointFlowInvariant.bounded_of_cartanBounds (hr : radical ℝ L = center ℝ L)
    {f : L → ℝ} (hf : IsRealAdjointFlowInvariant f) (hb : HasRealAdjointCartanBounds f) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 (0 : L), IsRegular ℝ x → f x ≤ B := by
  suffices h : ∀ n : ℕ, ∀ (M : Type u) [LieRing M] [LieAlgebra ℝ M]
      [FiniteDimensional ℝ M], finrank ℝ M = n → radical ℝ M = center ℝ M →
      ∀ g : M → ℝ, IsRealAdjointFlowInvariant g → HasRealAdjointCartanBounds g →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 (0 : M), IsRegular ℝ x → g x ≤ B from h _ L rfl hr f hf hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ hdim hrad g hg hgb
    let : IsKilling ℝ (M ⧸ center ℝ M) := isKilling_centerQuotient hrad
    apply hg.bounded_of_directional hrad
    · obtain ⟨x, hx⟩ := (dense_realAdjointRegularSet (L := M)).nonempty
      obtain ⟨A, hA⟩ := hgb x hx
      exact ⟨A, hA.mono fun _ hy hz => hy (hz x)⟩
    intro x hn
    let s : M := adjointJordanSemisimpleElement (K := ℝ) x
    let Z := adjointCentralizer (K := ℝ) s
    let t : Z := ⟨s, lie_self s⟩
    let z : Z := adjointJordanCentralizerPoint (K := ℝ) x - t
    have hsz : t + z = adjointJordanCentralizerPoint (K := ℝ) x := by simp [z]
    have hxs : s + realAdjointCentralizerInclusion s z = x := congrArg Subtype.val hsz
    have hs := isSemisimple_ad_adjointJordanSemisimpleElement (K := ℝ) x
    have hz : IsUnit (adjointCentralizerTransverseAction (K := ℝ) s (t + z)) := by
      rw [hsz]
      exact isUnit_adjointCentralizerTransverseAction_jordan x
    have hlt : finrank ℝ Z < n := hdim ▸ finrank_adjointCentralizer_lt
      (fun h => hn ((ad_adjointJordanSemisimpleElement_eq_zero_iff (K := ℝ) x).mp h))
    have hrZ := (hasCentralRadical_iff ℝ Z).mp (hasCentralRadical_adjointCentralizer hs)
    have hZ := ih _ hlt Z rfl hrZ (fun y : Z => g y)
      (hg.restrictCentralizer (s := s)) (hgb.restrictCentralizer hs)
    rw [← hxs]
    exact directionalBound_of_centralizer hs z hz hg hZ

end Langlands.Archimedean
