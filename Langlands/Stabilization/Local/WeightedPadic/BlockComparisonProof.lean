import Langlands.Stabilization.Local.WeightedPadic.IntegralComparison
import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacterProof

/-! # Compatibility of the chamber weights at all levels -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal WeightedReal.RegularWeight TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

namespace WeightBlock

private theorem inverse_map {H K G L : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup L] [NormedSpace ℂ L] {i : H →L[ℂ] G} {j : K →L[ℂ] L}
    {A : H →L[ℂ] K} {A' : G →L[ℂ] L} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x, j (A x) = c • A' (i x)) (ha : A.IsInvertible) (ha' : A'.IsInvertible)
    (y : K) : i (A.inverse y) = c⁻¹ • A'.inverse (j y) := by
  apply ha'.injective
  rw [map_smul, ha'.self_apply_inverse, ← inv_smul_smul₀ hc (A' (i (A.inverse y))),
    ← h, ha.self_apply_inverse]

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B}
  {D : WeightBlock.{v,_,r,0} Λ V a} {D' : WeightBlock.{v,_,r,0} Λ W a}
  {S S' : Set (RealTorus Λ)}

set_option maxHeartbeats 600000 in
omit [FiniteDimensional ℝ B] in
/-- Independent scalings of forward and opposite operators cancel in the chamber formula. -/
theorem compare_chamber (T : Finset B) (s t : RealTorus Λ)
    (i : D.H →L[ℂ] D'.H) (j : D.K T →L[ℂ] D'.K T) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (ℓ : StrongDual ℝ a) (h : ∀ l ∈ ({0, ℓ, (2 : ℝ)⁻¹ • ℓ} : Set (StrongDual ℝ a)),
      (D.J s T l).IsInvertible ∧ (D'.J t T l).IsInvertible ∧
      (D.opp s T l).IsInvertible ∧ (D'.opp t T l).IsInvertible ∧
      (∀ x, j (D.J s T l x) = c • D'.J t T l (i x)) ∧
      (∀ y, i (D.opp s T l y) = d • D'.opp t T l (j y))) (x : D.H) :
    i (chamber a (D.J s) (D.opp s) T ℓ x) = chamber a (D'.J t) (D'.opp t) T ℓ (i x) := by
  have hp (l) (hl : l ∈ ({0, ℓ, (2 : ℝ)⁻¹ • ℓ} : Set (StrongDual ℝ a))) (y : D.H) :
      i (product a (D.J s) (D.opp s) T l y) =
        (d * c) • product a (D'.J t) (D'.opp t) T l (i y) := by
    obtain ⟨_, _, _, _, hj, hj'⟩ := h l hl
    simp only [product, ContinuousLinearMap.comp_apply, hj', hj, map_smul, mul_smul]
  obtain ⟨ha, ha', _, _, h0, _⟩ := h 0 (by simp)
  obtain ⟨hb, hb', hg, hg', _, _⟩ := h ((2 : ℝ)⁻¹ • ℓ) (by simp)
  have h₁ := inverse_map hc h0 ha ha'
  have h₂ := inverse_map (mul_ne_zero hd hc) (hp ((2 : ℝ)⁻¹ • ℓ) (by simp))
    (hg.comp hb) (hg'.comp hb')
  simp only [chamber, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.ringInverse_eq_inverse]
  rw [hp 0 (by simp), h₂, h₁, (h ℓ (by simp)).2.2.2.2.1, map_smul,
    smul_inv_smul₀ (mul_ne_zero hd hc), map_smul (D'.J t T 0).inverse, inv_smul_smul₀ hc]

open BanachWeight

/-- Intertwining the chamber operators as germs intertwines the regular weights. -/
theorem compare_weight (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (h : D.Regular R S) (h' : D'.Regular R S') {s t : RealTorus Λ} (hs : s ∈ S) (ht : t ∈ S')
    (i : D.H →L[ℂ] D'.H)
    (he : ∀ T ∈ parabolics R a, ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ x,
      i (chamber a (D.J s) (D.opp s) T ℓ x) = chamber a (D'.J t) (D'.opp t) T ℓ (i x))
    (x : D.H) : i (D.weight s x) = D'.weight t (i x) := by
  have : NeBot (𝓝[regular R a] 0) := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
  obtain ⟨hr, hw⟩ := h.2 s hs
  obtain ⟨hr', hw'⟩ := h'.2 t ht
  have h₁ := (regularWeight R a hR ha (D.J s) (D.opp s) hr).2.2.2.1
  have h₂ := (regularWeight R a hR ha (D'.J t) (D'.opp t) hr').2.2.2.1
  rw [hw] at h₁
  rw [hw'] at h₂
  have ev : Continuous (fun A : D.H →L[ℂ] D.H => i (A x)) :=
    i.continuous.comp (continuous_id.clm_apply continuous_const)
  have ev' : Continuous (fun A : D'.H →L[ℂ] D'.H => A (i x)) :=
    continuous_id.clm_apply continuous_const
  refine tendsto_nhds_unique_of_eventuallyEq ((ev.tendsto _).comp h₁) ((ev'.tendsto _).comp h₂) ?_
  have hg : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ T ∈ parabolics R a, ∀ y,
      i (chamber a (D.J s) (D.opp s) T ℓ y) = chamber a (D'.J t) (D'.opp t) T ℓ (i y) :=
    (eventually_all_finset _).mpr he
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds] with ℓ hℓ
  simp only [Function.comp_apply, weightedSum, _root_.sum_apply,
    _root_.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun T hT => congrArg (fun y => (theta a T ℓ)⁻¹ • y) (hℓ T hT x)

end WeightBlock

namespace RationalChambers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N N' : OpenSubgroup (rationalPoints X.G)} {D D' : C.Block τ} {S S' : Set (RealTorus Λ)}

private theorem ambient_fraction {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (T : ↥(parabolics R a))
    {J : IntertwinerFraction Λ H K} (hJ : J.Relative (C.chart T) e)
    (s t : RealTorus Λ) (ht : C.Ambient t) : J.imaginary (s + t) = J.imaginary s := by
  have h (x : Λ) (hx : x ∈ J.num.support ∪ J.den.support) :
      phase x (s + t) = phase x s := by
    rw [phase_add, ht, mul_one]
    refine (C.relative x).mpr ?_
    have he : Weighted.leviHeightLinear L.L (e.symm x) =
        Weighted.leviHeightLinear (C.chart T).L (e.symm x) := by
      apply Subtype.ext
      funext χ
      change (e.symm x).val (Weighted.leviFixedCharacter L.L χ) =
        (e.symm x).val (Weighted.leviFixedCharacter (C.chart T).L χ)
      apply congrArg (e.symm x).val
      apply Subtype.ext
      exact congrArg (fun f => characterRestrict f χ.val) (C.inclusions T).symm
    exact he.trans (hJ x hx)
  unfold IntertwinerFraction.imaginary IntertwinerFraction.value laurent Finsupp.sum
  congr 1
  · apply congrArg Inv.inv
    exact Finset.sum_congr rfl fun x hx =>
      congrArg (fun z : ℂ => z • J.den x) (h x (Finset.mem_union_right _ hx))
  · exact Finset.sum_congr rfl fun x hx =>
      congrArg (fun z : ℂ => z • J.num x) (h x (Finset.mem_union_left _ hx))

theorem IsWeightBlock.ambient (h : C.IsWeightBlock τ N D S)
    (s t : RealTorus Λ) (ht : C.Ambient t) :
    D.J (s + t) = D.J s ∧ D.opp (s + t) = D.opp s := by
  have he (T : Finset B) : D.J (s + t) T = D.J s T ∧ D.opp (s + t) T = D.opp s T := by
    by_cases hT : T ∈ parabolics R a
    · obtain ⟨_, _, _, _, J, J', _, _, _, hJ, hJ', _, hj⟩ := h.2.2.2.2.2.1 ⟨T, hT⟩
      constructor
      · funext ℓ
        rw [(hj (s+t) ℓ).1, (hj s ℓ).1, add_right_comm]
        exact ambient_fraction C.A.base hJ _ _ ht
      · funext ℓ
        rw [(hj (s+t) ℓ).2, (hj s ℓ).2, add_right_comm]
        exact ambient_fraction ⟨T, hT⟩ hJ' _ _ ht
    · have h0 := h.2.2.2.2.2.2.1 T hT
      exact ⟨(h0 _).1.trans (h0 _).1.symm, (h0 _).2.trans (h0 _).2.symm⟩
  exact ⟨funext fun T => (he T).1, funext fun T => (he T).2⟩

private theorem shift_tendsto (C : RationalChambers L e R a) (s : RealTorus Λ) :
    Tendsto (fun ℓ => s + C.shift ℓ) (𝓝 0) (𝓝 s) := by
  have h : Continuous C.shift := by
    apply QuotientAddGroup.continuous_mk.comp
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact continuous_id.clm_apply (continuous_const (y := C.realize x))
  have hz : C.shift 0 = 0 := rfl
  have ht : Tendsto (fun ℓ => s + C.shift ℓ) (𝓝 0) (𝓝 (s + C.shift 0)) :=
    (continuous_const.add h : Continuous (fun ℓ => s + C.shift ℓ)).tendsto 0
  rw [hz, add_zero] at ht
  exact ht

set_option maxHeartbeats 800000 in
private theorem chamber_germ (hl : FullLattice Λ)
    (h : C.IsWeightBlock τ N D S) (h' : C.IsWeightBlock τ N' D' S') (hn : N' ≤ N)
    {i : D.H →L[ℂ] D'.H} (hi : ∀ x, D'.incl (i x) = D.incl x)
    {s : RealTorus Λ} (hs : s ∈ S ∩ S') (T : Finset B) (hT : T ∈ parabolics R a) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ x, i (chamber a (D.J s) (D.opp s) T ℓ x) =
      chamber a (D'.J s) (D'.opp s) T ℓ (i x) := by
  let U : ↥(parabolics R a) := ⟨T, hT⟩
  obtain ⟨fin, q, m, n, J, O, hq, hJ, hO, _, _, hr, hj⟩ := h.2.2.2.2.2.1 U
  obtain ⟨fin', q', m', n', J', O', hq', hJ', hO', _, _, hr', hj'⟩ := h'.2.2.2.2.2.1 U
  obtain ⟨j, hjq⟩ := hq.inclusion hq' hn
  have hK : N.toSubgroup ≤ (C.chart U).L.chart.K := by
    change _ ≤ (C.A.parabolic U).chart.K
    rw [C.A.sameCompact U]
    exact h.1
  have hP : StandardIntegral.Factors C.baseChart := C.A.factor C.A.base
  have hQ : StandardIntegral.Factors (C.chart U) := C.A.factor U
  obtain ⟨c, hc, hcomp⟩ := StandardIntegral.compare hl hP hQ h.2.1 hq hq'.1 h.1 hK hi hjq hJ hJ'
  obtain ⟨d, hd, hop⟩ := StandardIntegral.compare hl hQ hP hq h.2.1 D'.inj hK h.1 hjq hi hO hO'
  have hnear : ∀ᶠ l in 𝓝 (0 : StrongDual ℝ a), s + C.shift l ∈ S ∩ S' :=
    (shift_tendsto C s).eventually ((h.2.2.1.inter h'.2.2.1).eventually_mem hs)
  have hhalf : Tendsto (fun l : StrongDual ℝ a => (2 : ℝ)⁻¹ • l) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero, id_eq] using
      (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
  filter_upwards [hnear, hhalf.eventually hnear] with ℓ hℓ hℓ'
  apply WeightBlock.compare_chamber T s s i j hc hd ℓ
  intro l hl'
  have hls : s + C.shift l ∈ S ∩ S' := by
    rcases hl' with rfl | hmem
    · exact hnear.self_of_nhds
    rcases hmem with rfl | hmem
    · exact hℓ
    · rw [Set.mem_singleton_iff.mp hmem]
      exact hℓ'
  obtain ⟨hA, hB⟩ := hr hls.1
  obtain ⟨hA', hB'⟩ := hr' hls.2
  change (D.J s U.val l).IsInvertible ∧ (D'.J s U.val l).IsInvertible ∧
      (D.opp s U.val l).IsInvertible ∧ (D'.opp s U.val l).IsInvertible ∧
      (∀ x, j (D.J s U.val l x) = c • D'.J s U.val l (i x)) ∧
      (∀ y, i (D.opp s U.val l y) = d • D'.opp s U.val l (j y))
  rw [(hj s l).1, (hj' s l).1, (hj s l).2, (hj' s l).2]
  exact ⟨hA.2, hA'.2, hB.2, hB'.2, hcomp _ hA hA', hop _ hB hB'⟩

/-- The weight at a finer level restricts to the weight at the original level. -/
theorem IsWeightBlock.nested (h : C.IsWeightBlock τ N D S)
    (h' : C.IsWeightBlock τ N' D' S') (hl : FullLattice Λ) (hn : N' ≤ N)
    {i : D.H →L[ℂ] D'.H} (hi : ∀ x, D'.incl (i x) = D.incl x) (x : D.H) (s : RealTorus Λ) :
    i (D.weight s x) = D'.weight s (i x) := by
  have hr := h.2.2.2.2.2.2.2
  have hr' := h'.2.2.2.2.2.2.2
  have hd : Dense (S ∩ S') := h.2.2.2.1.inter_of_isOpen_right h'.2.2.2.1 h'.2.2.1
  have he : (fun t => i (D.weight t x)) = fun t => D'.weight t (i x) := by
    apply Continuous.ext_on hd (i.continuous.comp (hr.continuous_weight.clm_apply continuous_const))
      (hr'.continuous_weight.clm_apply continuous_const)
    intro t ht
    exact WeightBlock.compare_weight C.A.roots C.A.flat hr hr' ht.1 ht.2 i
      (chamber_germ hl h h' hn hi ht) x
  exact congrFun he s

end RationalChambers

/-- Existence separately at each level implies ambient invariance and full comparison. -/
theorem blockComparison : BlockComparisonStatement.{u,v,r} := by
  intro hex F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl
  refine ⟨hex C τ hl, ?_⟩
  intro N D S h
  refine ⟨h.ambient, ?_⟩
  intro N' D' S' h' x y hxy s
  have h₁ : N ⊓ N' ≤ N := inf_le_left
  have h₂ : N ⊓ N' ≤ N' := inf_le_right
  obtain ⟨D₀, S₀, h₀⟩ := hex C τ hl (N ⊓ N') (fun _ hn => h.1 (h₁ hn))
  obtain ⟨i, hi⟩ := h.2.1.inclusion h₀.2.1 h₁
  obtain ⟨j, hj⟩ := h'.2.1.inclusion h₀.2.1 h₂
  have he : i x = j y := D₀.inj (by rw [hi, hj, hxy])
  rw [← hi, ← hj, h.nested h₀ hl h₁ hi, h'.nested h₀ hl h₂ hj, he]

end Langlands.Stabilization.Local.WeightedPadic
