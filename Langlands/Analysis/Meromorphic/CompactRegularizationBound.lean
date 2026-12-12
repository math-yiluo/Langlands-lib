import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.SeveralComplex.UniformSliceDivision
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Baire.Lemmas

/-! # Local bounds for compact families of scalar regularizations -/

noncomputable section

open Set Filter Metric TopologicalSpace
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A local meromorphic presentation supplies a circle with an open neighbourhood on
which the weighted meromorphic function is bounded on its given regular set. -/
private theorem exists_line_circle_with_bound {U W : Set E} {x : E}
    (hW : IsOpen W) (hx : x ∈ W) {f d : E → ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ, E) f U) (hd : ContinuousOn d W) :
    ∃ (u : E) (R : ℝ) (O : Set E) (m : ℕ),
      0 < R ∧ IsOpen O ∧ O ⊆ W ∧
      MapsTo (fun a : ℂ => x + a • u) (closedBall 0 R) W ∧
      MapsTo (fun a : ℂ => x + a • u) (sphere 0 R) O ∧
      ∀ z ∈ O ∩ U, ‖d z * f z‖ ≤ (m : ℝ) := by
  obtain ⟨B, hB, hBc, hxB, den, num, hden, hden_ne, hnum, hfrac⟩ := hf.2.2.2 x
  have hden' := hden.differentiableOn
  have hnum' := isHolomorphicOn_iff_differentiableOn_scalar.mp hnum
  have hgerm : ¬ den =ᶠ[𝓝 x] 0 := by
    intro hzero
    obtain ⟨S, hS, hSo, hxS⟩ := _root_.mem_nhds_iff.mp hzero
    obtain ⟨y, hy, hyne⟩ := hden_ne
    exact hyne (differentiableOn_eqOn_zero_of_isPreconnected hden' hB hBc.2
      (hSo.inter hB) inter_subset_right ⟨x, hxS, hxB⟩ (fun _ hz => hS hz.1) hy)
  obtain ⟨u, δ, R, hδ, hR, hR2, hline, hzero⟩ :=
    Langlands.Analysis.exists_division_line (hB.inter hW) ⟨hxB, hx⟩
      (hden'.mono inter_subset_left) hgerm
  let l (a : ℂ) : E := x + a • u
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hdisc : MapsTo l (closedBall 0 R) (B ∩ W) := fun a ha =>
    hline x (mem_ball_self hδ) (mem_ball.mpr ((mem_closedBall.mp ha).trans_lt hR2))
  let G := (B ∩ W) ∩ den ⁻¹' ({0}ᶜ : Set ℂ)
  have hG : IsOpen G :=
    (hden'.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hB.inter hW) isClosed_singleton.isOpen_compl
  have hGne (z : E) (hz : z ∈ G) : den z ≠ 0 := hz.2
  have hcircle : MapsTo l (sphere 0 R) G := by
    intro a ha
    have haR : ‖a‖ = R := by simpa only [sub_zero] using mem_sphere_iff_norm.mp ha
    have ha0 : a ≠ 0 := norm_pos_iff.mp (haR.symm ▸ hR)
    exact ⟨hdisc (sphere_subset_closedBall ha), hzero a ha0 haR.le⟩
  let q (z : E) : ℂ := d z * (num z / den z)
  have hq : ContinuousOn q G :=
    (hd.mono (fun _ hz => hz.1.2)).mul
      ((hnum'.continuousOn.mono (fun _ hz => hz.1.1)).div
        (hden'.continuousOn.mono (fun _ hz => hz.1.1)) hGne)
  have hK := (isCompact_sphere (0 : ℂ) R).image hl
  obtain ⟨b, hb⟩ := hK.bddAbove_image (hq.norm.mono hcircle.image_subset)
  obtain ⟨m, hm⟩ := exists_nat_gt b
  let O := G ∩ (fun z => ‖q z‖) ⁻¹' Iio (m : ℝ)
  refine ⟨u, R, O, m, hR, hq.norm.isOpen_inter_preimage hG isOpen_Iio,
    fun _ hz => hz.1.1.2, fun _ ha => (hdisc ha).2, ?_, ?_⟩
  · intro a ha
    exact ⟨hcircle ha, (hb ⟨l a, ⟨a, ha, rfl⟩, rfl⟩).trans_lt hm⟩
  · intro z hz
    have he : den z * f z = num z := by simpa [smul_eq_mul] using hfrac z ⟨hz.2, hz.1.1.1.1⟩
    have hqf : q z = d z * f z := by
      simp [q, ← he, mul_comm (den z), hGne z hz.1.1]
    exact hqf ▸ hz.1.2.le

universe u v w

/-- Scalar meromorphic evaluations linear and continuous in the input on their common
regular set give locally uniform bounds for holomorphic regularizations on compact families of
inputs. Only the inputs in the compact family require a holomorphic regularization. -/
def CompactRegularizationBoundStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℂ V] [BaireSpace V] {Y : Type w} [TopologicalSpace Y]
    {U W : Set E} {x : E}, IsOpen W → x ∈ W →
    ∀ {F : V → E → ℂ}, (∀ v, IsMeromorphicOn 𝓘(ℂ, E) (F v) U) →
    (∀ z ∈ U, ∃ L : V →L[ℂ] ℂ, ∀ v, L v = F v z) →
    ∀ {d : E → ℂ}, ContinuousOn d W → ∀ {C : Set Y}, IsCompact C →
    ∀ {φ : Y → V}, ContinuousOn φ C → ∀ {H : Y → E → ℂ},
    (∀ y ∈ C, DifferentiableOn ℂ (H y) W) →
    (∀ y ∈ C, ∀ z ∈ W ∩ U, H y z = d z * F (φ y) z) →
    ∃ M : ℝ, ∀ᶠ z in 𝓝 x, ∀ y ∈ C, ‖H y z‖ ≤ M

theorem exists_locally_uniform_bound_of_meromorphic_evaluations :
    CompactRegularizationBoundStatement.{u, v, w} := by
  intro E _ _ _ V _ _ _ _ _ _ Y _ U W x hW hx F hF hEval d hd C hC φ hφ H hH hEq
  classical
  choose L hL using hEval
  obtain ⟨B, hB⟩ := exists_seq_basis E
  let T (s : Finset ℕ) : Set E := ⋃ i ∈ s, B i
  have hT (s : Finset ℕ) : IsOpen (T s) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hB.isOpen (mem_range_self i)
  let I := {s : Finset ℕ // T s ⊆ W ∧ ∃ (u : E) (R : ℝ), 0 < R ∧
    MapsTo (fun a : ℂ => x + a • u) (closedBall 0 R) W ∧
    MapsTo (fun a : ℂ => x + a • u) (sphere 0 R) (T s)}
  let A (i : I × ℕ) : Set V := {v | ∀ z ∈ T i.1.1 ∩ U, ‖d z * F v z‖ ≤ (i.2 : ℝ)}
  have hA (i : I × ℕ) : IsClosed (A i) := by
    have he : A i = ⋂ z : (T i.1.1 ∩ U : Set E),
        {v : V | ‖d z.1 * L z.1 z.2.2 v‖ ≤ (i.2 : ℝ)} := by
      ext v
      simp [A, hL]
    rw [he]
    exact isClosed_iInter fun z =>
      isClosed_le (continuous_const.mul (L z.1 z.2.2).continuous).norm continuous_const
  have hcover : (⋃ i, A i) = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨u, R, O, m, hR, hO, hOW, hdisc, hcircle, hb⟩ :=
      exists_line_circle_with_bound hW hx (hF v) hd
    have hl : Continuous (fun a : ℂ => x + a • u) := by fun_prop
    let K := (fun a : ℂ => x + a • u) '' sphere 0 R
    let good := {i : ℕ | B i ⊆ O}
    have hKO : K ⊆ O := hcircle.image_subset
    have hKB : K ⊆ ⋃ i ∈ good, B i := by
      intro z hz
      obtain ⟨_, ⟨i, rfl⟩, hzi, hi⟩ := hB.exists_subset_of_mem_open (hKO hz) hO
      exact mem_iUnion₂.mpr ⟨i, hi, hzi⟩
    obtain ⟨s, hs, hsfin, hKs⟩ :=
      ((isCompact_sphere (0 : ℂ) R).image hl).elim_finite_subcover_image
        (fun i (_ : i ∈ good) => hB.isOpen (mem_range_self i)) hKB
    have hTO : T hsfin.toFinset ⊆ O := by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      exact hs (hsfin.mem_toFinset.mp hi) hzi
    have hKT : K ⊆ T hsfin.toFinset := by
      simpa only [T, Set.Finite.mem_toFinset] using hKs
    let i : I := ⟨hsfin.toFinset, hTO.trans hOW, u, R, hR, hdisc,
      fun a ha => hKT ⟨a, ha, rfl⟩⟩
    exact mem_iUnion.mpr ⟨(i, m), fun z hz => hb z ⟨hTO hz.1, hz.2⟩⟩
  obtain ⟨i, v₀, hv₀⟩ := nonempty_interior_of_iUnion_of_closed hA hcover
  have hSmall : ∀ᶠ v : V in 𝓝 0, ∀ z ∈ T i.1.1 ∩ U, ‖d z * F v z‖ ≤ 2 * (i.2 : ℝ) := by
    have hnear : ∀ᶠ v : V in 𝓝 0, v₀ + v ∈ interior (A i) :=
      (continuous_const.add continuous_id).continuousAt.eventually_mem
        (isOpen_interior.mem_nhds (show v₀ + 0 ∈ interior (A i) by simpa using hv₀))
    filter_upwards [hnear] with v hv z hz
    have he : d z * F v z = d z * F (v₀ + v) z - d z * F v₀ z := by
      simp only [← hL z hz.2, map_add, mul_add, add_sub_cancel_left]
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (interior_subset hv z hz)
      (interior_subset hv₀ z hz))
  have hscale : ∀ᶠ a : ℂ in 𝓝 0, ∀ v ∈ φ '' C, ∀ z ∈ T i.1.1 ∩ U,
      ‖d z * F (a • v) z‖ ≤ 2 * (i.2 : ℝ) := by
    refine (hC.image_of_continuousOn hφ).eventually_forall_of_forall_eventually ?_
    intro v _
    have hc : ContinuousAt (fun p : ℂ × V => p.1 • p.2) (0, v) := by fun_prop
    have hmem : {w : V | ∀ z ∈ T i.1.1 ∩ U, ‖d z * F w z‖ ≤ 2 * (i.2 : ℝ)} ∈
        𝓝 ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact hSmall
    exact hc.eventually_mem hmem
  obtain ⟨a, ha, ha0⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := ({0}ᶜ : Set ℂ)) hscale).and self_mem_nhdsWithin).exists
  let M := (2 * (i.2 : ℝ)) / ‖a‖
  have ha0' : a ≠ 0 := ha0
  have hbound (y : Y) (hy : y ∈ C) (z : E) (hz : z ∈ T i.1.1 ∩ U) :
      ‖H y z‖ ≤ M := by
    rw [hEq y hy z ⟨i.1.2.1 hz.1, hz.2⟩]
    have he : d z * F (a • φ y) z = a * (d z * F (φ y) z) := by
      simp only [← hL z hz.2, map_smul, smul_eq_mul]
      ring
    apply (le_div_iff₀ (norm_pos_iff.mpr ha0')).2
    rw [mul_comm, ← norm_mul, ← he]
    exact ha (φ y) (mem_image_of_mem φ hy) z hz
  have hbound' (y : Y) (hy : y ∈ C) (z : E) (hz : z ∈ T i.1.1) : ‖H y z‖ ≤ M := by
    have hc := (hH y hy).continuousOn.norm.continuousAt (hW.mem_nhds (i.1.2.1 hz))
    have hcl := (hF 0).2.1.open_subset_closure_inter (hT i.1.1) hz
    simpa only [isClosed_Iic.closure_eq, mem_Iic] using
      hc.continuousWithinAt.mem_closure (t := Iic M) hcl (hbound y hy)
  obtain ⟨u, R, hR, hdisc, hcircle⟩ := i.1.2.2
  have hl : Continuous (fun p : E × ℂ => p.1 + p.2 • u) := by fun_prop
  have hdisc' : ∀ᶠ z in 𝓝 x, MapsTo (fun a : ℂ => z + a • u) (closedBall 0 R) W :=
    (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually
      (fun a ha => hl.continuousAt.eventually_mem (hW.mem_nhds (hdisc ha)))
  have hcircle' : ∀ᶠ z in 𝓝 x, MapsTo (fun a : ℂ => z + a • u) (sphere 0 R) (T i.1.1) :=
    (isCompact_sphere (0 : ℂ) R).eventually_forall_of_forall_eventually
      (fun a ha => hl.continuousAt.eventually_mem ((hT i.1.1).mem_nhds (hcircle ha)))
  refine ⟨M, ?_⟩
  filter_upwards [hdisc', hcircle'] with z hz hz' y hy
  have hs : DifferentiableOn ℂ (fun a : ℂ => H y (z + a • u)) (closedBall 0 R) :=
    (hH y hy).comp ((differentiable_const z).add
      (differentiable_id.smul_const u)).differentiableOn hz
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 hR
    (hs.diffContOnCl_ball Subset.rfl) (fun a ha => hbound' y hy _ (hz' ha))

end Langlands.Analysis.Meromorphic
