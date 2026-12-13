import Langlands.BaseChange.Unitary.UnramifiedUniformRankOneScalarTest
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellIntegral
import Langlands.Representation.Induction.CompactQuotientProof

/-! # The reciprocal of the simple normalizing factor on the unitary axis -/

noncomputable section
open Filter Topology
namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}

lemma TorusCoordinates.tendsto_radialTwist (T : TorusCoordinates B) (χ : B.UnramifiedCharacter)
    (ν : T.Lattice →+ ℝ) (t : B.borel.M) :
    Tendsto (fun s => ((T.radialTwist χ ν s).toMonoidHom t : ℂ)) (𝓝[>] 0)
      (𝓝 (χ.toMonoidHom t : ℂ)) := by
  let F := fun s : ℝ => (χ.toMonoidHom t : ℂ) *
    (Real.exp (-s * ν (T.valuation t).toAdd) : ℂ)
  have h : Continuous F := by unfold F; fun_prop
  have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [show F 0 = (χ.toMonoidHom t : ℂ) by simp [F]] at h'
  exact h'

private lemma small_factor {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ = 1) :
    1 - u * z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, hz, mul_one] at he
  exact hu.ne he.symm

private lemma inv_nat_norm {q : ℕ} (hq : 1 < q) : ‖(q : ℂ)⁻¹‖ < 1 := by
  rw [norm_inv, Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)

lemma RootData.tendsto_inv_simple_c {χ : B.UnramifiedCharacter} (hχ : χ.IsUnitary)
    {i : Fin R.count} (hi : R.inversions (R.reflection i) = {i}) (ν : T.Lattice →+ ℝ) :
    Tendsto (fun s => (R.c (T.radialTwist χ ν s) (R.reflection i))⁻¹) (𝓝[>] 0)
        (𝓝 (R.rankOneC i (R.z χ i))⁻¹) ∧
      ((R.rankOneC i (R.z χ i))⁻¹ = 0 ↔ RankOneScalar R χ i) := by
  have hz : ‖R.z χ i‖ = 1 := hχ _
  have ht : Tendsto (fun s => R.z (T.radialTwist χ ν s) i) (𝓝[>] 0) (𝓝 (R.z χ i)) :=
    T.tendsto_radialTwist χ ν _
  have hq : 1 < (R.kind i).qRoot T.q := one_lt_pow₀ T.one_lt_q (R.positive_degree i).ne'
  have ha := inv_nat_norm hq
  simp only [RootData.c, hi, Finset.prod_singleton, RootData.rankOneC, RankOneScalar]
  cases hk : R.kind i with
  | reduced f =>
    rw [hk] at ha
    have hn := small_factor ha hz
    simp only [inv_div]
    exact ⟨(tendsto_const_nhds.sub ht).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)) hn,
      by rw [div_eq_zero_iff, or_iff_left hn, sub_eq_zero, eq_comm]⟩
  | multipliable f =>
    rw [hk] at ha
    have hf := R.positive_degree i
    rw [hk] at hf
    change 0 < f at hf
    let b : ℂ := ((Real.sqrt (((RankOneKind.multipliable f).qHalf T.q : ℕ) : ℝ))⁻¹ : ℝ)
    have hb : ‖b‖ < 1 := by
      have hx : 1 < (RankOneKind.multipliable f).qHalf T.q :=
        one_lt_pow₀ T.one_lt_q (by positivity)
      unfold b
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact_mod_cast hx))
    have hn₁ := small_factor (u := (((RankOneKind.multipliable f).qRoot T.q : ℂ)⁻¹ * b))
      (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt ha) hz
    have hn₂ : 1 + b * R.z χ i ≠ 0 := by
      simpa using small_factor (u := -b) (by rwa [norm_neg]) hz
    have hn := mul_ne_zero hn₁ hn₂
    simp only [inv_div]
    refine ⟨(tendsto_const_nhds.sub (ht.pow 2)).div
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)).mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul ht))) hn, ?_⟩
    rw [div_eq_zero_iff, or_iff_left hn, sub_eq_zero, eq_comm, sq_eq_one_iff]

open MeasureTheory
variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [IsTopologicalGroup G] [LocallyCompactSpace G] {χ : B.UnramifiedCharacter}

set_option maxHeartbeats 650000 in
/-- On the kernel of evaluation at one, the normalized operator can be evaluated
without continuation of the integral. -/
theorem eval_simple_normalized (hI : UnramifiedSimpleCellIntegral R M D) (hχ : χ.IsUnitary)
    {i : Fin R.count} (hi : i ∈ R.simple) (hinv : R.inversions (R.reflection i) = {i})
    {A : Endomorphism χ} (hA : IsNormalizedSelfIntertwiner R χ (R.reflection i) A) :
    ∃ n : B.WeylRepresentative, n.classOf = R.reflection i ∧
      let U := B.intertwiningRadical n
      letI : MeasurableSpace U := borel U
      letI : BorelSpace U := ⟨rfl⟩
      haveI : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
      let du := BorelData.compactOpenHaar
        (BorelData.restrictLevel B.level U (B.isClosed_intertwiningRadical n))
      ∀ f : B.principalSeries χ, B.eval χ f 1 = 0 →
        let H := fun x : U => B.eval χ f ((n.element : G)⁻¹ * x)
        Integrable H du ∧ B.eval χ (A f) 1 = (R.rankOneC i (R.z χ i))⁻¹ * ∫ x, H x ∂du := by
  obtain ⟨n, ν, hn, -, hA⟩ := hA
  refine ⟨n, hn, ?_⟩
  intro U du f h0 H
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
  have hf : IsLocallyConstant (B.eval χ f) := Induction.eval_isLocallyConstant B.borel.P
    (B.trivialRadical.covariance B.borel.halfModulus χ.smoothCharacter.toSmoothRep.representation) f
  obtain ⟨m, a, t, he⟩ := hI i hi n hn _ (hf.comp_continuous
    (continuous_subtype_val (p := fun g => g ∈ B.level.subgroup))) h0
  obtain ⟨fs, hflat, -, hlim⟩ := hA f
  obtain ⟨hint, heq⟩ := he χ f (fun _ => rfl)
  refine ⟨hint, ?_⟩
  rw [show (∫ x, H x ∂du) = _ from heq]
  have hs := tendsto_finsetSum Finset.univ (fun (j : Fin m) _ =>
    (tendsto_const_nhds (x := a j)).mul (T.tendsto_radialTwist χ ν (t j)))
  apply tendsto_nhds_unique (hlim 1)
  refine ((RootData.tendsto_inv_simple_c hχ hinv ν).1.mul hs).congr' ?_
  filter_upwards with s
  simp only [Subgroup.coe_one, mul_one]
  rw [(he _ (fs s) (hflat s)).2]

/-- A commuting operator preserving the kernel of evaluation at one is scalar. -/
lemma scalar_of_eval_kernel {A : Endomorphism χ}
    (h : ∀ f : B.principalSeries χ, B.eval χ f 1 = 0 → B.eval χ (A f) 1 = 0) :
    ∃ z : ℂ, A = z • Representation.IntertwiningMap.id _ := by
  have he : ∃ z : ℂ, ∀ f, B.eval χ (A f) 1 = z * B.eval χ f 1 := by
    by_cases h0 : ∀ f, B.eval χ f 1 = 0
    · exact ⟨0, fun f => (h0 _).trans (zero_mul _).symm⟩
    push Not at h0
    obtain ⟨v, hv⟩ := h0
    refine ⟨B.eval χ (A v) 1 / B.eval χ v 1, fun f => ?_⟩
    have hp := h (B.eval χ v 1 • f - B.eval χ f 1 • v) (by
      change B.eval χ v 1 * B.eval χ f 1 - B.eval χ f 1 * B.eval χ v 1 = 0
      ring)
    rw [map_sub, map_smul, map_smul] at hp
    change B.eval χ v 1 * B.eval χ (A f) 1 - B.eval χ f 1 * B.eval χ (A v) 1 = 0 at hp
    field_simp
    linear_combination hp
  obtain ⟨z, hz⟩ := he
  refine ⟨z, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have ht := hz ((B.principalSeries χ).representation g f)
  rw [Representation.IntertwiningMap.isIntertwining _ _ A g f] at ht
  change B.eval χ (A f) (1 * g) = z * B.eval χ f (1 * g) at ht
  rw [one_mul] at ht
  exact ht

end Langlands.BaseChange.Unitary.PrincipalSeries
