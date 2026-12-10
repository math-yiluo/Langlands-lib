import Langlands.Analysis.SmoothIteratedFDerivSymm
import Langlands.Representation.RealReductive.UnitaryLieChamberWallGeometry
import Langlands.Representation.RealReductive.UnitaryLieSimpleWallOddLimits
import Langlands.Representation.RealReductive.UnitaryCartan.WeylDerivatives

/-! # Reflection of the jet difference at a simple angular wall -/

open Filter Function MeasureTheory Set Topology
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Orderings" => UnitaryWeylGroup ι n

private theorem tendsto_mul_const_punctured {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ => t * c) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  have h : Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => t * c) := continuous_id.mul continuous_const
    simpa only [zero_mul] using hcont.tendsto 0
  exact tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => mul_ne_zero ht.ne' hc⟩

/-- The boundary jet is symmetric in its direction arguments. -/
theorem unitaryLieChamberJet_comp_perm (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : Orderings) {x : Angles}
    (hx : x ∈ closure (unitaryLieAngleChamber w)) {r : ℕ}
    (v : Fin r → Angles) (e : Equiv.Perm (Fin r)) :
    unitaryLieChamberJet μ F w r x (v ∘ e) = unitaryLieChamberJet μ F w r x v := by
  have : NeBot (𝓝[unitaryLieAngleChamber w] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h := tendsto_unitaryLieChamberJet μ hF hS w r hx
  have ht (u : Fin r → Angles) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Angles) ℂ u).continuous.tendsto
      (unitaryLieChamberJet μ F w r x)).comp h
  refine tendsto_nhds_unique_of_eventuallyEq (ht (v ∘ e)) (ht v) ?_
  filter_upwards [eventually_mem_nhdsWithin] with θ hθ
  exact Langlands.Analysis.iteratedFDeriv_comp_perm_of_contDiffAt
    (contDiffAt_unitaryWeightedLieOrbital μ hF hS (unitaryLieAngleChamber_subset_regular w hθ))
    (by simp) v e

/-- Odd pure normal jets agree between chambers incident to a simple wall. -/
theorem unitaryLieChamberJet_eq_wallNormal_odd (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) {i : ι} {k l : Fin n} (hkl : k < l)
    {x : Angles} (hx : x ∈ unitaryLieSimpleWall i k l)
    (hball : x ∈ Metric.ball (0 : Angles) Real.pi) (w w' : Orderings)
    (hw : x ∈ closure (unitaryLieAngleChamber w))
    (hw' : x ∈ closure (unitaryLieAngleChamber w')) (q : ℕ) :
    unitaryLieChamberJet μ F w (2 * q + 1) x (fun _ => unitaryLieWallNormal i k l) =
      unitaryLieChamberJet μ F w' (2 * q + 1) x (fun _ => unitaryLieWallNormal i k l) := by
  let r := 2 * q + 1
  let N := unitaryLieWallNormal i k l
  obtain ⟨L, hL⟩ := tendsto_unitaryWeightedLieOrbital_wallNormal_odd μ hF hS hkl hx
    (unitaryAngle_eq_of_circlePoint_eq_of_mem_ball hball) q
  have heq (u : Orderings) (hu : x ∈ closure (unitaryLieAngleChamber u)) :
      unitaryLieChamberJet μ F u r x (fun _ => N) = L := by
    obtain ⟨a, ha, hray⟩ := exists_tendsto_unitaryLieSimpleWall_chamber_normal hkl hx u hu
    let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Angles) ℂ (fun _ => N)
    have ht := (e.continuous.tendsto (unitaryLieChamberJet μ F u r x)).comp
      ((tendsto_unitaryLieChamberJet μ hF hS u r hu).comp hray)
    exact tendsto_nhds_unique ht (hL.comp (tendsto_mul_const_punctured ha))
  exact (heq w hw).trans (heq w' hw').symm

/-- The number of direction arguments equal to the chosen wall normal. -/
def unitaryLieWallNormalCount (i : ι) (k l : Fin n) {r : ℕ} (v : Fin r → Angles) : ℕ :=
  ∑ a, if v a = unitaryLieWallNormal i k l then 1 else 0

private theorem unitaryLieWallNormalCount_comp_perm (i : ι) (k l : Fin n) {r : ℕ}
    (v : Fin r → Angles) (e : Equiv.Perm (Fin r)) :
    unitaryLieWallNormalCount i k l (v ∘ e) = unitaryLieWallNormalCount i k l v :=
  Equiv.sum_comp e (fun a => if v a = unitaryLieWallNormal i k l then 1 else 0)

/-- Incident chamber jets agree on every tuple of normals and tangents with
an odd number of normal slots. -/
theorem unitaryLieChamberJet_eq_wallMixed_odd (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) {i : ι} {k l : Fin n} (hkl : k < l)
    (w w' : Orderings) {r : ℕ} (v : Fin r → Angles)
    (hv : ∀ a, v a = unitaryLieWallNormal i k l ∨ v a (i, k) = v a (i, l))
    (hodd : Odd (unitaryLieWallNormalCount i k l v)) {x : Angles}
    (hx : x ∈ unitaryLieSimpleWall i k l)
    (hball : x ∈ Metric.ball (0 : Angles) Real.pi)
    (hw : x ∈ closure (unitaryLieAngleChamber w))
    (hw' : x ∈ closure (unitaryLieAngleChamber w')) :
    unitaryLieChamberJet μ F w r x v = unitaryLieChamberJet μ F w' r x v := by
  induction r generalizing x with
  | zero =>
    simp [unitaryLieWallNormalCount] at hodd
  | succ r ih =>
    let N := unitaryLieWallNormal i k l
    by_cases hn : ∀ a, v a = N
    · have hcount : unitaryLieWallNormalCount i k l v = r + 1 := by
        simp [unitaryLieWallNormalCount, show ∀ a, v a = unitaryLieWallNormal i k l from hn]
      have hlen : Odd (r + 1) := hcount ▸ hodd
      obtain ⟨q, hq⟩ := hlen
      have heq : r + 1 = 2 * q + 1 := by omega
      rw [show v = (fun _ => N) from funext hn]
      rw [heq]
      exact unitaryLieChamberJet_eq_wallNormal_odd μ hF hS hkl hx hball w w' hw hw' q
    · obtain ⟨a, ha⟩ := not_forall.mp hn
      let e : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 a
      let u := v ∘ e
      let L : ℝ → Angles := fun t => x + t • u 0
      have hhead : u 0 = v a := by simp [u, e]
      have hhead_ne : u 0 ≠ unitaryLieWallNormal i k l := hhead.symm ▸ ha
      have htan : u 0 (i, k) = u 0 (i, l) := by
        rw [hhead]
        exact (hv a).resolve_left ha
      have htodd : Odd (unitaryLieWallNormalCount i k l (Fin.tail u)) := by
        have hcount : unitaryLieWallNormalCount i k l u =
            unitaryLieWallNormalCount i k l (Fin.tail u) := by
          simp only [unitaryLieWallNormalCount, Fin.sum_univ_succ, ite_eq_right hhead_ne, zero_add,
            Fin.tail_def]
          rfl
        rw [← hcount, unitaryLieWallNormalCount_comp_perm i k l v e]
        exact hodd
      have hclose := eventually_unitaryLieSimpleWall_tangentLine hx htan
      have hline := tendsto_unitaryAngle_affineLine_zero x (u 0)
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), L t ∈ Metric.ball (0 : Angles) Real.pi :=
        hline.eventually (Metric.isOpen_ball.mem_nhds hball)
      have hevent : (unitaryLieChamberDirectionalJet μ F w (Fin.tail u) ∘ L)
          =ᶠ[𝓝 (0 : ℝ)] (unitaryLieChamberDirectionalJet μ F w' (Fin.tail u) ∘ L) := by
        filter_upwards [hclose, hnear] with t ht hb
        exact ih (Fin.tail u) (fun b => hv (e b.succ)) htodd ht.1 hb (ht.2 w hw) (ht.2 w' hw')
      have hdL : HasDerivAt L (u 0) 0 := by
        simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const (u 0)).const_add x
      have hd (s : Orderings) (hs : x ∈ closure (unitaryLieAngleChamber s)) :
          HasDerivAt (unitaryLieChamberDirectionalJet μ F s (Fin.tail u) ∘ L)
            (unitaryLieChamberJet μ F s (r + 1) x u) 0 := by
        have ht : ∀ᶠ t in 𝓝 (0 : ℝ), L t ∈ closure (unitaryLieAngleChamber s) :=
          hclose.mono fun _ hy => hy.2 s hs
        have h := HasFDerivWithinAt.comp_hasDerivAt_of_eq (0 : ℝ)
          (hasFDerivWithinAt_unitaryLieChamberDirectionalJet μ hF hS s (Fin.tail u) hs)
          hdL ht (by simp [L])
        simpa only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail] using h
      calc
        unitaryLieChamberJet μ F w (r + 1) x v =
            unitaryLieChamberJet μ F w (r + 1) x u :=
          (unitaryLieChamberJet_comp_perm μ hF hS w hw v e).symm
        _ = unitaryLieChamberJet μ F w' (r + 1) x u :=
          ((hd w hw).congr_of_eventuallyEq hevent.symm).unique (hd w' hw')
        _ = unitaryLieChamberJet μ F w' (r + 1) x v :=
          unitaryLieChamberJet_comp_perm μ hF hS w' hw' v e

/-- The difference of two incident chamber jets is invariant under reflection
in a simple wall, acting diagonally on the directions. -/
theorem unitaryLieChamberJet_sub_wallSwap (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) {i : ι} {k l : Fin n} (hkl : k < l)
    {x : Angles} (hx : x ∈ unitaryLieSimpleWall i k l)
    (hball : x ∈ Metric.ball (0 : Angles) Real.pi) (w w' : Orderings)
    (hw : x ∈ closure (unitaryLieAngleChamber w))
    (hw' : x ∈ closure (unitaryLieAngleChamber w')) {r : ℕ} (v : Fin r → Angles) :
    (unitaryLieChamberJet μ F w r x - unitaryLieChamberJet μ F w' r x)
      (fun a => permuteUnitaryAngles (unitaryLieWallSwap i k l) (v a)) =
    (unitaryLieChamberJet μ F w r x - unitaryLieChamberJet μ F w' r x) v := by
  let J := unitaryLieChamberJet μ F w r x - unitaryLieChamberJet μ F w' r x
  let R := (permuteUnitaryAnglesLinear (unitaryLieWallSwap i k l)).toContinuousLinearMap
  let D := (J.compContinuousLinearMap (fun _ => R) - J).toMultilinearMap
  let N := unitaryLieWallNormal i k l
  have hN : R N = -N := by
    change permuteUnitaryAngles (unitaryLieWallSwap i k l) N = -N
    rw [permuteUnitaryAngles_unitaryLieWallSwap i hkl]
    have hdiff : N (i, k) - N (i, l) = 2 := by
      norm_num [N, unitaryLieWallNormal_left hkl, unitaryLieWallNormal_right hkl]
    rw [hdiff]
    ext q
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have htan (u : Angles) (hu : u (i, k) = u (i, l)) : R u = u := by
    change permuteUnitaryAngles (unitaryLieWallSwap i k l) u = u
    rw [permuteUnitaryAngles_unitaryLieWallSwap i hkl, hu, sub_self, zero_smul, sub_zero]
  have htest (u : Fin r → Angles)
      (hu : ∀ a, u a = unitaryLieWallNormal i k l ∨ u a (i, k) = u a (i, l)) : D u = 0 := by
    let s (a : Fin r) : ℝ := (-1) ^ (if u a = unitaryLieWallNormal i k l then 1 else 0 : ℕ)
    have hreflect : (fun a => R (u a)) = fun a => s a • u a := by
      funext a
      by_cases ha : u a = unitaryLieWallNormal i k l
      · have ha' : u a = N := ha
        simpa [s, ha, ha'] using hN
      · simp [s, ha, htan _ ((hu a).resolve_left ha)]
    have hprod : (∏ a, s a) = (-1 : ℝ) ^ unitaryLieWallNormalCount i k l u :=
      Finset.prod_pow_eq_pow_sum _ _ _
    change J (fun a => R (u a)) - J u = 0
    rw [hreflect, show J (fun a => s a • u a) = (∏ a, s a) • J u from
      J.toMultilinearMap.map_smul_univ s u, hprod]
    rcases Nat.even_or_odd (unitaryLieWallNormalCount i k l u) with he | ho
    · rw [he.neg_one_pow, one_smul, sub_self]
    · have hJ : J u = 0 :=
        sub_eq_zero.mpr (unitaryLieChamberJet_eq_wallMixed_odd μ hF hS hkl w w' u hu ho
          hx hball hw hw')
      rw [hJ, smul_zero, sub_zero]
  let c (a : Fin r) : ℝ := (v a (i, k) - v a (i, l)) / 2
  let t (a : Fin r) : Angles := v a - c a • N
  have ht (a : Fin r) : t a (i, k) = t a (i, l) := by
    change v a (i, k) - c a * N (i, k) = v a (i, l) - c a * N (i, l)
    rw [show N (i, k) = 1 from unitaryLieWallNormal_left hkl,
      show N (i, l) = -1 from unitaryLieWallNormal_right hkl]
    dsimp [c]
    ring
  have hv : v = t + (fun a => c a • N) := by
    funext a
    exact (sub_add_cancel (v a) (c a • N)).symm
  have hD : D v = 0 := by
    rw [hv, D.map_add_univ]
    apply Finset.sum_eq_zero
    intro S _
    let u : Fin r → Angles := S.piecewise t (fun _ => N)
    let b : Fin r → ℝ := S.piecewise (fun _ => 1) c
    have hu (a : Fin r) : u a = unitaryLieWallNormal i k l ∨ u a (i, k) = u a (i, l) := by
      by_cases ha : a ∈ S
      · right
        simpa [u, Finset.piecewise, ha] using ht a
      · left
        simp [u, ha, N]
    have he : S.piecewise t (fun a => c a • N) = fun a => b a • u a := by
      funext a
      by_cases ha : a ∈ S <;> simp [b, u, Finset.piecewise, ha]
    rw [he, D.map_smul_univ b u, htest u hu, smul_zero]
  exact sub_eq_zero.mp hD

end

end Langlands.RealReductive
