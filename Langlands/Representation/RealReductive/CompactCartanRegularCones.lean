import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # Uniform cones in the regular set of an elliptic Cartan -/

set_option autoImplicit false

open Filter Set Metric
open scoped Topology

namespace Langlands.RealReductive.RealReductiveGroup

private theorem small_exp_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |z.im| / 2 ≤ ‖Complex.exp z - 1‖ := by
  have he := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have h := norm_sub_norm_le z (Complex.exp z - 1)
  rw [norm_sub_rev z] at h
  nlinarith [Complex.abs_im_le_norm z, norm_nonneg z]

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι]

private theorem same_sign_bound {a b c t : ℝ} (ht : 0 < t)
    (hs : 0 < a ↔ 0 < b) (hb : 2 * c ≤ |b|) : c * t ≤ |a + t * b| / 2 := by
  by_cases ha : 0 < a
  · rw [abs_of_pos (hs.mp ha)] at hb
    nlinarith [le_abs_self (a + t * b)]
  · rw [abs_of_nonpos (le_of_not_gt (mt hs.mpr ha))] at hb
    nlinarith [neg_le_abs (a + t * b)]

private theorem local_root_bounds (χ : ι → ℂ) (L : ι → V →ₗ[ℝ] ℂ)
    {U : Set V} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ U ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ Z : V, ‖Z‖ < 2 * r → ∀ i,
        ‖L i Z‖ ≤ 1 / 2 ∧ (χ i ≠ 1 → c ≤ ‖χ i * Complex.exp (L i Z) - 1‖) := by
  have h : ∀ᶠ p : ℝ × V in 𝓝 (0, 0), p.2 ∈ U ∧ ∀ i,
      ‖L i p.2‖ ≤ 1 / 2 ∧ (χ i ≠ 1 → p.1 ≤ ‖χ i * Complex.exp (L i p.2) - 1‖) := by
    refine (show ∀ᶠ p : ℝ × V in 𝓝 (0, 0), p.2 ∈ U from
      continuous_snd.continuousAt.preimage_mem_nhds hU).and (eventually_all.mpr fun i => ?_)
    have hL : Continuous (fun p : ℝ × V => L i p.2) :=
      (L i).continuous_of_finiteDimensional.comp continuous_snd
    refine (hL.norm.continuousAt.eventually (gt_mem_nhds (by simp : ‖L i (0 : V)‖ < 1 / 2))
      |>.mono fun p hp => le_of_lt hp).and ?_
    by_cases hi : χ i = 1
    · exact Eventually.of_forall fun _ hne => (hne hi).elim
    have he : Continuous (fun p : ℝ × V => ‖χ i * Complex.exp (L i p.2) - 1‖) := by fun_prop
    exact (continuous_fst.continuousAt.eventually_lt he.continuousAt
      (by simp [sub_ne_zero.mpr hi])).mono fun _ hp _ => hp.le
  rw [nhds_prod_eq] at h
  obtain ⟨C, hC, W, hW, hCW⟩ := mem_prod_iff.mp h
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  have key (c) (hc : c ∈ C) (Z : V) (hZ : ‖Z‖ < 2 * (δ / 2)) :=
    hCW (show (c, Z) ∈ C ×ˢ W from ⟨hc, hδW (by rw [mem_ball, dist_zero_right]; linarith)⟩)
  refine ⟨δ / 2, by positivity, fun Z hZ => (key _ (mem_of_mem_nhds hC) Z ?_).1, ?_⟩
  · rw [mem_ball, dist_zero_right] at hZ
    linarith
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hC] with c hc Z hZ
    exact (key c hc Z hZ).2

private theorem direction_ball (χ : ι → ℂ) (L : ι → V →ₗ[ℝ] ℂ)
    {r : ℝ} {Y : V} (hY : ‖Y‖ < r) (hreg : ∀ i, χ i = 1 → (L i Y).im ≠ 0) :
    ∃ K : Set V, IsCompact K ∧ (interior K).Nonempty ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ Z ∈ K, ‖Z‖ < r ∧ ∀ i, χ i = 1 →
        (0 < (L i Y).im ↔ 0 < (L i Z).im) ∧ 2 * c ≤ |(L i Z).im| := by
  have h : ∀ᶠ p : ℝ × V in 𝓝 (0, Y), ‖p.2‖ < r ∧ ∀ i, χ i = 1 →
      (0 < (L i Y).im ↔ 0 < (L i p.2).im) ∧ 2 * p.1 ≤ |(L i p.2).im| := by
    refine (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hY).and
      (eventually_all.mpr fun i => ?_)
    by_cases hi : χ i = 1
    · have hL : Continuous (fun p : ℝ × V => (L i p.2).im) :=
        Complex.continuous_im.comp ((L i).continuous_of_finiteDimensional.comp continuous_snd)
      have hsign : ∀ᶠ p : ℝ × V in 𝓝 (0, Y), 0 < (L i Y).im ↔ 0 < (L i p.2).im := by
        rcases lt_or_gt_of_ne (hreg i hi) with hneg|hpos
        · filter_upwards [hL.continuousAt.eventually_lt continuousAt_const hneg] with p hp
          exact iff_of_false hneg.not_gt hp.not_gt
        · filter_upwards [continuousAt_const.eventually_lt hL.continuousAt hpos] with p hp
          exact iff_of_true hpos hp
      have hbound : ∀ᶠ p : ℝ × V in 𝓝 (0, Y), 2 * p.1 < |(L i p.2).im| :=
        (continuousAt_const.mul continuous_fst.continuousAt).eventually_lt hL.abs.continuousAt
          (by simpa using abs_pos.mpr (hreg i hi))
      filter_upwards [hsign, hbound] with p hs hb _
      exact ⟨hs, hb.le⟩
    · exact Eventually.of_forall fun _ h => (hi h).elim
  rw [nhds_prod_eq] at h
  obtain ⟨C, hC, W, hW, hCW⟩ := mem_prod_iff.mp h
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨closedBall Y δ, isCompact_closedBall _ _, ⟨Y, mem_interior_iff_mem_nhds.mpr
    (closedBall_mem_nhds _ hδ)⟩, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hC] with c hc Z hZ
  exact hCW (show (c, Z) ∈ C ×ˢ W from ⟨hc, hδW hZ⟩)

private theorem chart_cones (χ : ι → ℂ) (L : ι → V →ₗ[ℝ] ℂ)
    (hL : ∀ i Y, (L i Y).re = 0) {U : Set V} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ᶠ S : Finset {K : Set V // IsCompact K ∧ (interior K).Nonempty} in atTop,
      ∀ X : V, ‖X‖ < r → (∀ i, χ i * Complex.exp (L i X) ≠ 1) →
        ∃ K ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ Z ∈ K.val, t • Z ∈ U ∧
          ∀ i, c * t ≤ ‖χ i * Complex.exp (L i (X + t • Z)) - 1‖ := by
  classical
  obtain ⟨r, hr, hU', hb⟩ := local_root_bounds χ L hU
  let Good (σ : Set ι) (Y : V) :=
    ‖Y‖ < r ∧ (∀ i, χ i = 1 → (L i Y).im ≠ 0) ∧ {i | 0 < (L i Y).im} = σ
  have hdirs : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ᶠ S : Finset {K : Set V // IsCompact K ∧ (interior K).Nonempty} in atTop,
      ∀ σ, (∃ Y, Good σ Y) → ∃ K ∈ S, ∀ Z ∈ K.val, ‖Z‖ < r ∧ ∀ i, χ i = 1 →
        (i ∈ σ ↔ 0 < (L i Z).im) ∧ 2 * c ≤ |(L i Z).im| := by
    simp only [eventually_all]
    intro σ h
    obtain ⟨Y, hY, hreg, rfl⟩ := h
    obtain ⟨K, hK, hKi, hdir⟩ := direction_ball χ L hY hreg
    let k : {K : Set V // IsCompact K ∧ (interior K).Nonempty} := ⟨K, hK, hKi⟩
    filter_upwards [hdir] with c hc
    filter_upwards [eventually_finset_mem_atTop k] with S hS
    exact ⟨k, hS, hc⟩
  refine ⟨r, hr, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb, hdirs] with c hc hcB hcD
  filter_upwards [hcD] with S hS X hX hreg
  have hgood : Good {i | 0 < (L i X).im} X := by
    refine ⟨hX, fun i hi him => hreg i ?_, rfl⟩
    rw [hi, show L i X = 0 from Complex.ext (hL i X) him, Complex.exp_zero, one_mul]
  obtain ⟨K, hK, hdir⟩ := hS _ ⟨X, hgood⟩
  refine ⟨K, hK, fun t ht ht' Z hZ => ?_⟩
  obtain ⟨hZr, hsign⟩ := hdir Z hZ
  have hnorm : ‖t • Z‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg Z) ht') hZr
  refine ⟨hU' (by rwa [mem_ball, dist_zero_right]), fun i => ?_⟩
  obtain ⟨hsmall, haway⟩ := hcB (X + t • Z) ((norm_add_le _ _).trans_lt (by linarith)) i
  by_cases hi : χ i = 1
  · rw [hi, one_mul]
    refine le_trans ?_ (small_exp_lower hsmall)
    rw [map_add, map_smul, Complex.add_im, Complex.smul_im, smul_eq_mul]
    exact same_sign_bound ht (hsign i hi).1 (hsign i hi).2
  · exact (mul_le_of_le_one_right (le_of_lt (show 0 < c from hc)) ht').trans (haway hi)

private theorem compact_cones {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [CompactSpace B] (χ : ι → B → ℂ) (L : ι → V →ₗ[ℝ] ℂ)
    (hL : ∀ i Y, (L i Y).re = 0) (e : V → B) (he : IsOpenMap e) (h0 : e 0 = 1)
    (hχ : ∀ i b X, χ i (b * e X) = χ i b * Complex.exp (L i X))
    {U : Set V} (hU : U ∈ 𝓝 0) :
    ∃ (c : ℝ) (_ : 0 < c) (_ : c ≤ 1) (S : Finset (Set V)),
      (∀ K ∈ S, IsCompact K ∧ (interior K).Nonempty) ∧
      ∀ b : B, (∀ i, χ i b ≠ 1) → ∃ K ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ Z ∈ K, t • Z ∈ U ∧ ∀ i, c * t ≤ ‖χ i (b * e (t • Z)) - 1‖ := by
  classical
  choose r hr hc using fun b : B => chart_cones (fun i => χ i b) L hL hU
  let W (b : B) := (fun X => b * e X) '' ball (0 : V) (r b)
  have hW (b : B) : W b ∈ 𝓝 b := by
    have ho : IsOpen (W b) := ((isOpenMap_mul_left b).comp he) _ isOpen_ball
    exact ho.mem_nhds ⟨0, mem_ball_self (hr b), by simp [h0]⟩
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover W hW
  have hfin := (eventually_all_finset T).mpr (fun b _ => hc b)
  have hlt : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨c, hc', hc1, hS⟩ := (eventually_mem_nhdsWithin.and (hlt.and hfin)).exists
  obtain ⟨S, hSc⟩ := ((eventually_all_finset T).mpr hS).exists
  refine ⟨c, hc', le_of_lt hc1, S.image Subtype.val, ?_, ?_⟩
  · intro K hK
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hK
    exact k.property
  intro b hreg
  obtain ⟨a, ha, X, hX, rfl⟩ := mem_iUnion₂.mp (show b ∈ ⋃ a ∈ T, W a by rw [hT]; trivial)
  rw [mem_ball, dist_zero_right] at hX
  obtain ⟨K, hK, hd⟩ := hSc a ha X hX (fun i => by rw [← hχ]; exact hreg i)
  refine ⟨K.val, Finset.mem_image_of_mem _ hK, fun t ht ht' Z hZ => ?_⟩
  obtain ⟨hZU, hbound⟩ := hd t ht ht' Z hZ
  refine ⟨hZU, fun i => ?_⟩
  rw [hχ, hχ, mul_assoc, ← Complex.exp_add, ← map_add]
  exact hbound i

end Chart

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

/-- A finite family of compact direction sets suffices to move any regular point
linearly away from every wall while remaining in a prescribed translated chart. -/
theorem exists_regular_cones (hR : R.IsConnectedRealPoints)
    (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    {U : Set (R.cartanZeroLieAlgebra h)} (hU : U ∈ 𝓝 0) :
    ∃ (c : ℝ) (_ : 0 < c) (_ : c ≤ 1) (S : Finset (Set (R.cartanZeroLieAlgebra h))),
      (∀ K ∈ S, IsCompact K ∧ (interior K).Nonempty) ∧
      ∀ x ∈ R.rhoCoverRegularSet h P, ∃ K ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ Z ∈ K,
        t • Z ∈ U ∧ ∀ α ∈ P, c * t ≤ ‖(R.cartanRootCharacter h α
          (x * R.rhoCoverExp hR hh.1 hP (t • Z)).val.1 : ℂ) - 1‖ := by
  let hI := connectedRealPointsInnerType A G R hR
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  let e := R.cartanZeroExpToSubgroup hR hh.1.1
  let χ (i : P) (b : R.cartanSubgroup h) : ℂ := R.cartanRootCharacter h i.val b
  let L (i : P) := i.val.comp (R.cartanZeroToCartan h)
  have hL (i : P) (Y) : (L i Y).re = 0 :=
    (R.isImaginaryCartanRoot_of_isEllipticCartan_of_innerType hR hI hh (hP.isCartanRoot i.2)).2 _
  have h0 : e 0 = 1 := congrArg (fun x : R.rhoCover h P => x.val.1)
    (rhoCoverExp_zero hR hh.1 hP)
  have hχ (i : P) (b) (X) : χ i (b * e X) = χ i b * Complex.exp (L i X) := by
    simp only [χ, e, map_mul, Units.val_mul, L, LinearMap.comp_apply,
      R.cartanRootCharacter_cartanZeroExp hR hh.1 (hP.isCartanRoot i.2)]
  obtain ⟨c, hc, hc1, S, hS, hd⟩ := compact_cones χ L hL e
    (isOpenMap_cartanZeroExpToSubgroup hR hh.1.1) h0 hχ hU
  refine ⟨c, hc, hc1, S, hS, fun x hx => ?_⟩
  obtain ⟨K, hK, hdir⟩ := hd x.val.1 (fun i => hx _ i.2)
  refine ⟨K, hK, fun t ht ht' Z hZ => ?_⟩
  obtain ⟨hZU, hb⟩ := hdir t ht ht' Z hZ
  exact ⟨hZU, fun α hα => hb ⟨α, hα⟩⟩

end Langlands.RealReductive.RealReductiveGroup
