import Langlands.Stabilization.Descent.PGL2Germ
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Tactic.FinCases

/-! # Construction of a positive local germ on the neutral quotient -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Langlands.QuotientIntegration Matrix MeasureTheory Filter Topology Set
open scoped ContDiff Topology Matrix.Norms.Operator

namespace PGL2Involution.Germ

private abbrev Mat (k : Type) := Matrix (Fin 2) (Fin 2) k

variable {k : Type} [NontriviallyNormedField k]

private theorem valM : (M k).val = !![0, -1; 1, 0] := rfl

private theorem valScalar (c : kˣ) (g : GL2 k) :
    (GeneralLinearGroup.scalar (Fin 2) c * g).val = c.val • g.val := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_eq_diagonal_mul]

private theorem torus_iff (g : GL2 k) : ProjGenLinGroup.mk g ∈ torus k ↔ g ∈ upstairs k := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨z, hz, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff'.mp he
    exact (upstairs k).mul_mem hx (Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_center_iff.mp hz (M k)).symm)
  · exact fun hg => ⟨g, hg, rfl⟩

private theorem cosets : ∃ e : Q k ≃ LeftQuotient (torus k),
    ∀ g : GL2 k, e (Quotient.mk _ g) = Quotient.mk _ (ProjGenLinGroup.mk g) := by
  have eqv (g g' : GL2 k) : QuotientGroup.rightRel (upstairs k) g g' ↔
      QuotientGroup.rightRel (torus k) (ProjGenLinGroup.mk g) (ProjGenLinGroup.mk g') := by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul,
      torus_iff]
  let π : Q k → LeftQuotient (torus k) := Quotient.map' ProjGenLinGroup.mk
    (fun g g' h => (eqv g g').mp h)
  refine ⟨Equiv.ofBijective π ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro q r
    induction q using Quotient.inductionOn with | h g =>
      induction r using Quotient.inductionOn with | h g' =>
        exact fun h => Quotient.sound ((eqv g g').mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with | h x =>
      obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
      exact ⟨Quotient.mk _ g, rfl⟩

private theorem good : ∀ᶠ t : k in 𝓝 0, t ^ 2 + 1 ≠ 0 :=
  (show Continuous (fun t : k => t ^ 2 + 1) by fun_prop).continuousAt.eventually_ne
    (by simp)

private theorem chart (k : Type) [NontriviallyNormedField k] : LocalChart k := by
  refine ⟨cosets, ?_, ?_⟩
  · intro U hU
    have h10 : Continuous (fun g : GL2 k => g.val 1 0) := by fun_prop
    have one : (M k).val 1 0 ≠ 0 := one_ne_zero
    have ht : Tendsto (fun g : GL2 k => g.val 0 0 / g.val 1 0) (𝓝 (M k)) (𝓝 0) := by
      have h := (show Continuous (fun g : GL2 k => g.val 0 0) by fun_prop).continuousAt.div
        h10.continuousAt one
      simpa [ContinuousAt, valM] using! h
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ht.eventually (inter_mem hU good)),
      nhdsWithin_le_nhds (h10.continuousAt.eventually_ne one)] with g hg hu hc
    have hm := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hg)
    rw [Units.val_mul, Units.val_mul, valM] at hm
    have hb := congrArg (fun A : Mat k => A 0 0) hm
    have hd := congrArg (fun A : Mat k => A 1 0) hm
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hb hd
    refine ⟨_, hu.1, hu.2, ?_⟩
    let u := Units.mk0 (g.val 1 0) hc
    have he : GeneralLinearGroup.scalar (Fin 2) u * nearby k _ hu.2 = g := by
      apply Units.ext
      rw [valScalar]
      change g.val 1 0 • (!![g.val 0 0 / g.val 1 0, -1; 1, g.val 0 0 / g.val 1 0] : Mat k) = g.val
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ hc, hb, hd]
    exact (congrArg ProjGenLinGroup.mk he).symm.trans (by rw [map_mul,
      ProjGenLinGroup.mk_scalar, one_mul])
  · filter_upwards [good] with t h
    refine ⟨h, Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext ?_)⟩
    rw [Units.val_mul, Units.val_mul, valM]
    change (!![t, -1; 1, t] : Mat k) * _ = _ * !![t, -1; 1, t]
    simp

/-- The conjugate at zero controls the whole family by scalar translation. -/
private def Y (q : Q k) : Mat k := (q.out⁻¹ * M k * q.out).val

private theorem Y_mk (g : GL2 k) : Y (leftQuotientMap (upstairs k) g) =
    (g⁻¹ * M k * g).val := by
  let q := leftQuotientMap (upstairs k) g
  have he : q.out * g⁻¹ ∈ upstairs k := QuotientGroup.rightRel_apply.mp
    (Quotient.exact (Quotient.out_eq q).symm)
  have h := Subgroup.mem_centralizer_singleton_iff.mp he
  change (q.out⁻¹ * M k * q.out).val = _
  simpa [mul_assoc] using congrArg (fun x => (q.out⁻¹ * x * g).val) h.symm

private theorem contY : Continuous (Y (k := k)) := by
  apply (leftQuotient_isOpenQuotientMap (upstairs k)).isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def, Y_mk]
  fun_prop

private theorem shift (t : k) (h : t ^ 2 + 1 ≠ 0) (g : GL2 k) :
    (g⁻¹ * nearby k t h * g).val = t • (1 : Mat k) + (g⁻¹ * M k * g).val := by
  have ht : (nearby k t h).val = t • (1 : Mat k) + (M k).val := by
    rw [valM]
    change (!![t, -1; 1, t] : Mat k) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one_apply]
  simp only [Units.val_mul, ht, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, Units.inv_mul]

private theorem orbit_val (t : k) (h : t ^ 2 + 1 ≠ 0) (q : Q k) :
    (orbit k t h q).val = t • (1 : Mat k) + Y q := shift t h q.out

private theorem orbit_mk (t : k) (h : t ^ 2 + 1 ≠ 0) (g : GL2 k) :
    orbit k t h (Quotient.mk _ g) = g⁻¹ * nearby k t h * g := by
  apply Units.ext
  rw [orbit_val, shift, ← Y_mk]
  rfl

private theorem det_shift (t : k) (h : t ^ 2 + 1 ≠ 0) (q : Q k) :
    (t • (1 : Mat k) + Y q).det = t ^ 2 + 1 := by
  rw [← orbit_val t h, orbit, Units.val_mul, Units.val_mul, det_mul, det_mul,
    mul_right_comm, ← det_mul, Units.inv_mul, det_one, one_mul]
  change (!![t, -1; 1, t] : Mat k).det = _
  simp [det_fin_two, sq]

/-- The columns are the first basis vector and its image by the matrix. -/
private def frame (A : Mat k) : Mat k := !![1, A 0 0; 0, A 1 0]

private theorem contFrame : Continuous (frame (k := k)) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop

/-- The inverse of an invertible frame represents the original left coset. -/
private theorem frame_eq (q : Q k) (b : GL2 k) (hb : b.val = frame (Y q)) :
    leftQuotientMap (upstairs k) b⁻¹ = q := by
  have hsq : Y q * Y q = -1 := by
    have hM : (M k).val * (M k).val = -1 := by simp [valM, one_fin_two]
    unfold Y
    simp only [Units.val_mul, mul_assoc, ← mul_assoc q.out.val (q.out⁻¹).val,
      Units.mul_inv, one_mul]
    rw [← mul_assoc (M k).val, hM]
    simp
  have he : Y q * b.val = b.val * (M k).val := by
    rw [hb, valM]
    have h0 := congrArg (fun A : Mat k => A 0 0) hsq
    have h1 := congrArg (fun A : Mat k => A 1 0) hsq
    simp [mul_apply, Fin.sum_univ_two, one_apply] at h0 h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frame, mul_apply, Fin.sum_univ_two, h0, h1]
  have hc : q.out⁻¹ * M k * q.out * b = b * M k := Units.ext he
  have hm : q.out * b ∈ upstairs k := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa [mul_assoc] using congrArg (q.out * ·) hc.symm
  refine Eq.trans (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)) (Quotient.out_eq q)
  simpa only [inv_inv] using hm

variable [ProperSpace k]

private theorem compactGL {K : Set (Mat k)} (hc : IsCompact K)
    (hu : ∀ A ∈ K, A.det ≠ 0) : IsCompact ((Units.val : GL2 k → Mat k) ⁻¹' K) := by
  have : CompleteSpace (Mat k) := FiniteDimensional.complete k _
  exact Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hc
    (fun A hA => ⟨GeneralLinearGroup.mkOfDetNeZero A (hu A hA), rfl⟩)

private theorem compactQ {K : Set (Mat k)} (hc : IsCompact K)
    (hu : ∀ A ∈ K, A 1 0 ≠ 0) : ∃ L : Set (Q k), IsCompact L ∧ ∀ q, Y q ∈ K → q ∈ L := by
  have hb := compactGL (hc.image contFrame) (by
    rintro _ ⟨A, hA, rfl⟩
    simpa [frame, det_fin_two] using hu A hA)
  refine ⟨_, hb.image ((leftQuotient_isOpenQuotientMap (upstairs k)).continuous.comp
    continuous_inv), ?_⟩
  intro q hq
  have hd : (frame (Y q)).det ≠ 0 := by simpa [frame, det_fin_two] using hu _ hq
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, ⟨_, hq, rfl⟩, frame_eq q _ rfl⟩

private theorem roots {K : Set k} (hc : IsCompact K) (hu : ∀ x ∈ K, x ≠ 0) :
    IsCompact {c : kˣ | c.val ^ 2 ∈ K} := by
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hc' : IsCompact {x : k | x ^ 2 ∈ K} := by
    refine (isCompact_closedBall (0 : k) (R + 1)).of_isClosed_subset
      (hc.isClosed.preimage (show Continuous fun x : k => x ^ 2 by fun_prop)) ?_
    intro x hx
    have h := hR _ hx
    simp only [id_eq, norm_pow] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  exact Units.isEmbedding_val₀.isInducing.isCompact_preimage' hc' (fun x hx =>
    ⟨Units.mk0 x (fun he => hu _ hx (by simp [he])), rfl⟩)

private def eval (t : k) (p : kˣ × Q k) : Mat k := p.1.val • (t • (1 : Mat k) + Y p.2)

omit [ProperSpace k] in
private theorem contEval : Continuous (Function.uncurry (eval (k := k))) := by
  unfold Function.uncurry eval
  have := contY (k := k)
  fun_prop

/-- Over a compact part of the matrix chart we can bound both integration variables
uniformly near zero. The determinant controls the scalar and the frame controls the coset. -/
private theorem uniformSupport {K : Set (Mat k)} (hc : IsCompact K)
    (hu : ∀ A ∈ K, A.det ≠ 0 ∧ A 1 0 ≠ 0) :
    ∃ L : Set (kˣ × Q k), IsCompact L ∧
      ∀ᶠ t in 𝓝 (0 : k), ∀ p, eval t p ∈ K → p ∈ L := by
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp (good (k := k))
  obtain ⟨T, hTc, hTi, htg⟩ := exists_compact_subset ho h0
  have hTg : ∀ ⦃x⦄, x ∈ T → x ^ 2 + 1 ≠ (0 : k) := htg.trans hU
  have hT := mem_interior_iff_mem_nhds.mp hTi
  let D := (fun p : Mat k × k => p.1.det / (p.2 ^ 2 + 1)) '' (K ×ˢ T)
  have hD : IsCompact D := (hc.prod hTc).image_of_continuousOn
    ((continuous_fst.matrix_det.continuousOn).div (by fun_prop) (fun _ hp => hTg hp.2))
  have hC := roots hD (by
    rintro _ ⟨⟨A, t⟩, ⟨hA, ht⟩, rfl⟩
    exact div_ne_zero (hu _ hA).1 (hTg ht))
  have hA := ((hc.prod hC).prod hTc).image
    (show Continuous (fun p : (Mat k × kˣ) × k =>
      (p.1.2.val)⁻¹ • p.1.1 - p.2 • (1 : Mat k)) from
      ((by fun_prop : Continuous (fun p : (Mat k × kˣ) × k => p.1.2.val)).inv₀
        (fun p => p.1.2.ne_zero) |>.smul (by fun_prop)).sub (by fun_prop))
  obtain ⟨L, hL, hLy⟩ := compactQ hA (by
    rintro _ ⟨⟨⟨A, c⟩, t⟩, ⟨⟨hA, _⟩, _⟩, rfl⟩
    simpa [one_apply] using mul_ne_zero (inv_ne_zero c.ne_zero) (hu _ hA).2)
  refine ⟨_, hC.prod hL, ?_⟩
  filter_upwards [hT] with t ht
  rintro ⟨c, q⟩ he
  have h : t ^ 2 + 1 ≠ 0 := hTg ht
  have hcd : c.val ^ 2 ∈ D := by
    refine ⟨⟨eval t (c, q), t⟩, ⟨he, ht⟩, ?_⟩
    simp only [eval, det_smul, Fintype.card_fin, det_shift t h, mul_div_cancel_right₀ _ h]
  refine ⟨hcd, hLy _ ⟨⟨⟨eval t (c, q), c⟩, t⟩, ⟨⟨he, hcd⟩, ht⟩, ?_⟩⟩
  simp [eval, inv_smul_smul₀ c.ne_zero]

section Tests
omit [ProperSpace k]

private def normalized (A : Mat k) : Mat k := (A 1 0)⁻¹ • A
private def liftTest (r : k → ℝ) (B : Mat k → ℝ) (A : Mat k) : ℝ :=
  r (A 1 0) * B (normalized A)

private def region (k : Type) [NontriviallyNormedField k] : Set (Mat k) :=
  {A | A.det ≠ 0 ∧ A 1 0 ≠ 0}

private theorem region_mem : region k ∈ 𝓝 (M k).val := by
  exact inter_mem (continuous_id.matrix_det.continuousAt.eventually_ne
    (by simp [valM, det_fin_two]))
    ((show Continuous (fun A : Mat k => A 1 0) by fun_prop).continuousAt.eventually_ne
      (by simp [valM]))

private theorem norm_scalar (A : Mat k) (c : kˣ) : normalized (c.val • A) = normalized A := by
  simp [normalized, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ c.ne_zero]

/-- The closed incidence relation with the compact support of the bump projects to a
closed set. Its only possible point on the coordinate hyperplane is the zero matrix. -/
private theorem norm_zero_near {B : Mat k → ℝ} (hc : HasCompactSupport B)
    (hB : tsupport B ⊆ region k) {A : Mat k} (ha : A ≠ 0) (h : A 1 0 = 0) :
    ∀ᶠ X in 𝓝 A, B (normalized X) = 0 := by
  have : CompactSpace (tsupport B) := isCompact_iff_compactSpace.mp hc
  let S := {p : Mat k × tsupport B | p.1 = (p.1 1 0) • (p.2 : Mat k)}
  have hS : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _
    (isClosed_eq continuous_fst (by fun_prop))
  have hn : A ∉ Prod.fst '' S := by
    rintro ⟨⟨X, y⟩, hX, hx⟩
    change X = _ at hx
    subst X
    exact ha (by simpa [S, h] using hX)
  filter_upwards [hS.isOpen_compl.mem_nhds hn] with X hX
  by_contra hz
  have hx : normalized X ∈ tsupport B := subset_tsupport _ hz
  by_cases hc' : X 1 0 = 0
  · exact (hB hx).2 (by simp [normalized, hc'])
  · exact hX ⟨(X, ⟨_, hx⟩), show X = X 1 0 • normalized X by
      rw [normalized, smul_inv_smul₀ hc'], rfl⟩

private theorem realSmoothNorm {B : Mat ℝ → ℝ} (hc : HasCompactSupport B)
    (hB : tsupport B ⊆ region ℝ) (hs : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (B ∘ normalized) {A : Mat ℝ | A.det ≠ 0} := by
  intro A ha
  apply ContDiffAt.contDiffWithinAt
  by_cases h : A 1 0 = 0
  · have hn : A ≠ 0 := fun he => ha (by simp [he])
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (norm_zero_near hc hB hn h)
  · have hd : ContDiff ℝ ∞ (fun X : Mat ℝ => X 1 0) :=
      (entryLinearMap ℝ ℝ (1 : Fin 2) (0 : Fin 2)).toContinuousLinearMap.contDiff
    exact hs.contDiffAt.comp A ((hd.contDiffAt.inv h).smul contDiffAt_id)

private theorem lcNorm {B : Mat k → ℝ} (hc : HasCompactSupport B)
    (hB : tsupport B ⊆ region k) (hs : IsLocallyConstant B) :
    IsLocallyConstant (fun g : GL2 k => B (normalized g.val)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  by_cases h : g.val 1 0 = 0
  · have he := norm_zero_near hc hB g.ne_zero h
    rw [he.self_of_nhds]
    exact (Units.continuous_val.continuousAt (x := g)).eventually he
  · have hn : ContinuousAt (fun x : GL2 k => normalized x.val) g :=
      ((show Continuous (fun x : GL2 k => x.val 1 0) by fun_prop).continuousAt.inv₀ h).smul
        Units.continuous_val.continuousAt
    exact hn.eventually ((IsLocallyConstant.iff_eventually_eq _).mp hs _)

end Tests

private def Bump {X : Type} [TopologicalSpace X] (x : X) (U : Set X) (b : X → ℝ) : Prop :=
  tsupport b ⊆ U ∧ HasCompactSupport b ∧ Continuous b ∧ (∀ y, 0 ≤ b y) ∧ b x = 1

private theorem realBump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {U : Set E} (h : U ∈ 𝓝 x) :
    ∃ b : E → ℝ, Bump x U b ∧ ContDiff ℝ ∞ b := by
  obtain ⟨b, hU, hc, hs, hr, hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  exact ⟨b, ⟨hU, hc, hs.continuous, fun y => (hr (mem_range_self y)).1, hx⟩, hs⟩

private theorem finiteBump {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] {x : X} {U : Set X} (h : U ∈ 𝓝 x) :
    ∃ b : X → ℝ, Bump x U b ∧ IsLocallyConstant b := by
  classical
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨V, hV, hxV, hs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (inter_mem h hx)
  change IsClopen V at hV
  let b := V.indicator (fun _ => (1 : ℝ))
  have hl : IsLocallyConstant b := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    by_cases hy : y ∈ V
    · filter_upwards [hV.isOpen.mem_nhds hy] with z hz
      simp [b, hy, hz]
    · filter_upwards [hV.isClosed.isOpen_compl.mem_nhds hy] with z hz
      simp [b, hy, show z ∉ V from hz]
  have hsu : tsupport b ⊆ V := closure_minimal (support_indicator_subset ..) hV.isClosed
  refine ⟨b, ⟨hsu.trans (hs.trans inter_subset_left), ?_, hl.continuous, ?_, by simp [b, hxV]⟩, hl⟩
  · exact hK.of_isClosed_subset (isClosed_tsupport b) (hsu.trans (hs.trans inter_subset_right))
  · intro y
    by_cases hy : y ∈ V <;> simp [b, hy]

section Support
omit [ProperSpace k]

private theorem lift_cont {r : k → ℝ} {B : Mat k → ℝ}
    (hr : Bump 1 {0}ᶜ r) (hb : Bump (M k).val (region k) B) :
    Continuous (liftTest r B) := by
  have h := show Continuous (fun A : Mat k => A 1 0) by fun_prop
  rw [continuous_iff_continuousAt]
  intro A
  by_cases ha : A 1 0 = 0
  · have hn : A 1 0 ∉ tsupport r := fun hx => hr.1 hx ha
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [h.continuousAt.eventually ((isClosed_tsupport r).isOpen_compl.mem_nhds hn)]
      with X hx
    simp [liftTest, image_eq_zero_of_notMem_tsupport hx]
  · exact (hr.2.2.1.continuousAt.comp h.continuousAt).mul
      (hb.2.2.1.continuousAt.comp ((h.continuousAt.inv₀ ha).smul continuousAt_id))

private theorem lift_compact {r : k → ℝ} {B : Mat k → ℝ}
    (hr : Bump 1 {0}ᶜ r) (hb : Bump (M k).val (region k) B) :
    ∃ K : Set (Mat k), IsCompact K ∧ K ⊆ region k ∧ Function.support (liftTest r B) ⊆ K := by
  have hc : IsCompact ((fun p : k × Mat k => p.1 • p.2) '' (tsupport r ×ˢ tsupport B)) :=
    (IsCompact.prod hr.2.1 hb.2.1).image (by fun_prop)
  refine ⟨_, hc, ?_, ?_⟩
  · rintro _ ⟨⟨u, A⟩, ⟨hu, hA⟩, rfl⟩
    have h : u ≠ 0 := hr.1 hu
    exact ⟨by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ h) (hb.1 hA).1,
      mul_ne_zero h (hb.1 hA).2⟩
  · intro A ha
    have h := left_ne_zero_of_mul (show r (A 1 0) * B (normalized A) ≠ 0 from ha)
    have ht := subset_tsupport r h
    have hn : A 1 0 ≠ 0 := hr.1 ht
    exact ⟨(A 1 0, normalized A), ⟨ht, subset_tsupport B (right_ne_zero_of_mul ha)⟩,
      smul_inv_smul₀ hn A⟩

private theorem descends (B : Mat k → ℝ) (m : ℝ) : ∃ f : PGL2 k → ℝ,
    ∀ g : GL2 k, f (ProjGenLinGroup.mk g) = m * B (normalized g.val) := by
  let s : PGL2 k → GL2 k := Function.surjInv ProjGenLinGroup.mk_surjective
  refine ⟨fun x => m * B (normalized (s x).val), ?_⟩
  intro g
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp
    (show ProjGenLinGroup.mk g = ProjGenLinGroup.mk (s (ProjGenLinGroup.mk g)) from
      (Function.surjInv_eq ProjGenLinGroup.mk_surjective _).symm)
  change m * B (normalized (s _).val) = _
  rw [← hu, ← GeneralLinearGroup.scalar_commute, valScalar, norm_scalar]

end Support

section Integrals

private theorem reps {B : Mat k → ℝ} (hb : Bump (M k).val (region k) B)
    {f : PGL2 k → ℝ} {m : ℝ}
    (hf : ∀ g : GL2 k, f (ProjGenLinGroup.mk g) = m * B (normalized g.val)) :
    ∃ C : Set (GL2 k), IsCompact C ∧ Function.support f ⊆ ProjGenLinGroup.mk '' C := by
  refine ⟨_, compactGL hb.2.1 (fun _ h => (hb.1 h).1), ?_⟩
  intro x hx
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [Function.mem_support, hf] at hx
  have hn := subset_tsupport B (right_ne_zero_of_mul hx)
  have ha : g.val 1 0 ≠ 0 := fun he => (hb.1 hn).2 (by simp [normalized, he])
  let u := (Units.mk0 (g.val 1 0) ha)⁻¹
  refine ⟨GeneralLinearGroup.scalar (Fin 2) u * g, ?_, by simp⟩
  rw [mem_preimage, valScalar]
  exact hn

omit [ProperSpace k] in
private theorem scalarAverage [MeasurableSpace kˣ] [BorelSpace kˣ]
    (dc : Measure kˣ) [dc.IsHaarMeasure] {r : k → ℝ} (hr : Bump 1 {0}ᶜ r)
    {B : Mat k → ℝ} (hb : Bump (M k).val (region k) B) :
    ∃ m : ℝ, 0 < m ∧ ∀ g : GL2 k,
      Integrable (fun c : kˣ => liftTest r B (GeneralLinearGroup.scalar (Fin 2) c * g).val) dc ∧
      m * B (normalized g.val) =
        ∫ c : kˣ, liftTest r B (GeneralLinearGroup.scalar (Fin 2) c * g).val ∂dc := by
  let R := fun c : kˣ => r c.val
  have hcont : Continuous R := hr.2.2.1.comp Units.continuous_val
  have hc : IsCompact ((Units.val : kˣ → k) ⁻¹' tsupport r) :=
    Units.isEmbedding_val₀.isInducing.isCompact_preimage' hr.2.1
      (fun x hx => ⟨Units.mk0 x (hr.1 hx), rfl⟩)
  have hi : Integrable R dc := hcont.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hc (fun _ hx => subset_tsupport r hx))
  have hpos : 0 < ∫ c, R c ∂dc := integral_pos_of_integrable_nonneg_nonzero (x := 1)
    hcont hi (fun c => hr.2.2.2.1 _) (by simp [R, hr.2.2.2.2])
  refine ⟨_, hpos, fun g => ?_⟩
  simp only [valScalar, norm_scalar, liftTest, Matrix.smul_apply, smul_eq_mul]
  by_cases h : g.val 1 0 = 0
  · have hz : r 0 = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hr.1 hx rfl)
    have hB : B 0 = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hb.1 hx).2 rfl)
    simp [h, hz, normalized, hB]
  · let a := Units.mk0 (g.val 1 0) h
    change Integrable (fun c => R (c * a) * B (normalized g.val)) dc ∧
      _ = ∫ c, R (c * a) * B (normalized g.val) ∂dc
    simp_rw [mul_comm _ a]
    exact ⟨(hi.comp_mul_left a).mul_const _, by rw [integral_mul_const, integral_mul_left_eq_self]⟩

omit [ProperSpace k] in
private theorem root_limit : Tendsto (rootD k) (𝓝 0) (𝓝 ‖(2 : k)‖) := by
  have hc : ContinuousAt (rootD k) 0 := by
    unfold rootD
    apply ContinuousAt.sqrt
    apply ContinuousAt.norm
    exact continuousAt_const.div (by fun_prop) (by simp)
  have he : rootD k 0 = ‖(2 : k)‖ := by
    simp [rootD, show (4 : k) = 2 ^ 2 by norm_num, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  rw [← he]
  exact hc

/-- First integrate on the product, where the family has a common compact support.
The identity scalar and identity coset witness positivity at zero. -/
private theorem productIntegral [MeasurableSpace (kˣ × Q k)] [OpensMeasurableSpace (kˣ × Q k)]
    [T2Space (Q k)] (μ : Measure (kˣ × Q k)) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {r : k → ℝ} {B : Mat k → ℝ}
    (hr : Bump 1 {0}ᶜ r) (hb : Bump (M k).val (region k) B) :
    ∃ J : k → ℝ, 0 < J 0 ∧ Tendsto J (𝓝 0) (𝓝 (J 0)) ∧
      ∀ᶠ t in 𝓝 (0 : k), Integrable (fun p => liftTest r B (eval t p)) μ ∧
        (∫ p, liftTest r B (eval t p) ∂μ) = J t := by
  let F := fun t p => liftTest r B (eval t p)
  have hF : Continuous (Function.uncurry F) := (lift_cont hr hb).comp contEval
  obtain ⟨K, hK, hreg, hs⟩ := lift_compact hr hb
  obtain ⟨L, hL, hT⟩ := uniformSupport hK (fun _ hx => hreg hx)
  let T := {t : k | ∀ p, eval t p ∈ K → p ∈ L}
  have hsub (t : k) (ht : t ∈ T) : Function.support (F t) ⊆ L :=
    fun p hp => ht p (hs hp)
  have hi (t : k) (ht : t ∈ T) : Integrable (F t) μ :=
    Continuous.integrable_of_hasCompactSupport
      (hF.comp (continuous_const.prodMk continuous_id))
      (.of_support_subset_isCompact hL (hsub t ht))
  refine ⟨fun t => ∫ p, F t p ∂μ, ?_, ?_, ?_⟩
  · have h0 : (0 : k) ∈ T := hT.self_of_nhds
    let q₀ := leftQuotientMap (upstairs k) 1
    apply integral_pos_of_integrable_nonneg_nonzero (x := ((1 : kˣ), q₀))
      (hF.comp (continuous_const.prodMk continuous_id)) (hi 0 h0)
      (fun p => mul_nonneg (hr.2.2.2.1 _) (hb.2.2.2.1 _))
    have he : eval 0 ((1 : kˣ), q₀) = (M k).val := by
      simp only [eval, q₀, Y_mk]
      simp
    change liftTest r B (eval 0 ((1 : kˣ), q₀)) ≠ 0
    rw [he, liftTest, normalized, show (M k).val 1 0 = 1 from rfl, inv_one, one_smul,
      hr.2.2.2.2, hb.2.2.2.2, one_mul]
    exact one_ne_zero
  · exact (continuousOn_integral_of_compact_support (μ := μ) (f := F) (s := T) hL
      hF.continuousOn (fun t p ht hp => by_contra fun h => hp (hsub t ht h))).continuousAt hT
  · filter_upwards [hT] with t ht using ⟨hi t ht, rfl⟩

end Integrals

private theorem assemble {r : k → ℝ} {B : Mat k → ℝ}
    (hr : Bump 1 {0}ᶜ r) (hb : Bump (M k).val (region k) B)
    (smooth : (GL2 k → ℝ) → Prop)
    (hφ : smooth (fun g => liftTest r B g.val))
    (hs : ∀ m : ℝ, smooth (fun g => m * B (normalized g.val))) : LocalGerm k smooth := by
  have : CompleteSpace (Mat k) := FiniteDimensional.complete k _
  have : LocallyCompactSpace (Mat k) := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → k))
  have : SecondCountableTopology (Mat k) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → k))
  have hv : IsOpenEmbedding (Units.val : GL2 k → Mat k) := Units.isOpenEmbedding_val
  have : LocallyCompactSpace (GL2 k) := hv.locallyCompactSpace
  have : SecondCountableTopology (GL2 k) := hv.isInducing.secondCountableTopology
  have : SecondCountableTopology kˣ := Units.isEmbedding_val₀.isInducing.secondCountableTopology
  have : T2Space (Q k) := leftQuotient_t2Space (upstairs k) (isClosed_centralizer {M k})
  have : LocallyCompactSpace (Q k) := leftQuotient_locallyCompactSpace (upstairs k)
  have : SecondCountableTopology (Q k) :=
    (leftQuotient_isOpenQuotientMap (upstairs k)).secondCountableTopology
  let := borel kˣ
  let := borel (Q k)
  have : BorelSpace kˣ := ⟨rfl⟩
  have : BorelSpace (Q k) := ⟨rfl⟩
  intro dc _ ν _ _
  obtain ⟨m, hm, havg⟩ := scalarAverage dc hr hb
  obtain ⟨f, hf⟩ := descends B m
  obtain ⟨J, hJ, hcont, hi⟩ := productIntegral (dc.prod ν) hr hb
  let φ : GL2 k → ℝ := fun g => liftTest r B g.val
  have hav (g : GL2 k) : f (ProjGenLinGroup.mk g) =
      ∫ c : kˣ, φ (GeneralLinearGroup.scalar (Fin 2) c * g) ∂dc :=
    (hf g).trans (havg g).2
  have hM : B (normalized (M k).val) = 1 := by
    rw [normalized, show (M k).val 1 0 = 1 by rfl, inv_one, one_smul, hb.2.2.2.2]
  refine ⟨φ, f, J, hφ, ?_, fun g => mul_nonneg (hr.2.2.2.1 _) (hb.2.2.2.1 _), ?_, ?_,
    reps hb hf, fun g => ⟨(havg g).1, hav g⟩, ?_, hJ, ?_, hcont, root_limit.mul hcont⟩
  · obtain ⟨K, hK, hreg, hsu⟩ := lift_compact hr hb
    exact .of_support_subset_isCompact (compactGL hK (fun _ hx => (hreg hx).1))
      (fun g hg => hsu hg)
  · change 0 < r ((M k).val 1 0) * B (normalized (M k).val)
    rw [hM, show (M k).val 1 0 = 1 from rfl, hr.2.2.2.2, one_mul]
    exact zero_lt_one
  · rw [show f ∘ ProjGenLinGroup.mk = (fun g : GL2 k => m * B (normalized g.val))
        from funext hf]
    exact hs m
  · rw [epsilon, hf, hM, mul_one]
    exact hm
  · filter_upwards [good, hi] with t h hi'
    refine ⟨h, orbit_mk t h, ?_⟩
    let Φ := fun c q => φ (GeneralLinearGroup.scalar (Fin 2) c * orbit k t h q)
    have he : Function.uncurry Φ = (fun p => liftTest r B (eval t p)) := by
      funext p
      simp only [Function.uncurry, Φ, φ, valScalar, orbit_val, eval]
    have hint : Integrable (Function.uncurry Φ) (dc.prod ν) := by rw [he]; exact hi'.1
    have hj : (∫ p, Function.uncurry Φ p ∂dc.prod ν) = J t := by rw [he]; exact hi'.2
    have hf' : (fun q => f (ProjGenLinGroup.mk (orbit k t h q))) =
        (fun q => ∫ c, Function.uncurry Φ (c, q) ∂dc) := funext (fun q => hav (orbit k t h q))
    refine ⟨hint, ?_, (integral_prod _ hint).symm.trans hj, ?_⟩
    · rw [hf']
      exact hint.integral_prod_right
    · rw [hf']
      exact (integral_prod_symm _ hint).symm.trans hj

private theorem realGerm : LocalGerm ℝ RealSmooth := by
  obtain ⟨r, hr, hrs⟩ := realBump (isOpen_compl_singleton.mem_nhds
    (show (1 : ℝ) ∈ ({0} : Set ℝ)ᶜ from one_ne_zero))
  obtain ⟨B, hb, hbs⟩ := realBump (region_mem (k := ℝ))
  have h := realSmoothNorm hb.2.1 hb.1 hbs
  apply assemble hr hb RealSmooth
  · have hd : ContDiff ℝ ∞ (fun X : Mat ℝ => X 1 0) :=
      (entryLinearMap ℝ ℝ (1 : Fin 2) (0 : Fin 2)).toContinuousLinearMap.contDiff
    exact ⟨liftTest r B, (hrs.comp hd).contDiffOn.mul h, fun _ => rfl⟩
  · intro m
    exact ⟨fun A => m * B (normalized A), contDiffOn_const.mul h, fun _ => rfl⟩

private theorem padicGerm (p : ℕ) [Fact p.Prime] : LocalGerm ℚ_[p] IsLocallyConstant := by
  have : LocallyCompactSpace (Mat ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[p]))
  have : TotallyDisconnectedSpace (Mat ℚ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → ℚ_[p]))
  obtain ⟨r, hr, hrs⟩ := finiteBump (isOpen_compl_singleton.mem_nhds
    (show (1 : ℚ_[p]) ∈ ({0} : Set ℚ_[p])ᶜ from one_ne_zero))
  obtain ⟨B, hb, hbs⟩ := finiteBump (region_mem (k := ℚ_[p]))
  have h := lcNorm hb.2.1 hb.1 hbs
  apply assemble hr hb IsLocallyConstant
  · exact (hrs.comp_continuous (show Continuous (fun g : GL2 ℚ_[p] => g.val 1 0) by fun_prop)).mul h
  · exact fun m => h.comp (m * ·)

end PGL2Involution.Germ

open PGL2Involution.Germ

/-- The neutral regular germ from scalar averaging, over the reals and at every prime. -/
theorem pgl2Germ : PGL2GermStatement :=
  ⟨⟨chart ℝ, realGerm⟩, fun p _ => ⟨chart ℚ_[p], padicGerm p⟩⟩

end Langlands.Stabilization.Descent
