import Langlands.Representation.RealReductive.UnitaryLieChamberJetDerivative
import Langlands.Representation.RealReductive.UnitaryLieSimpleWallCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Angular chamber closures and lines through a simple wall -/

open Filter Function Set Topology
open scoped Classical

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n
local notation "Orderings" => UnitaryWeylGroup ι n

omit [Fintype ι] in
theorem tendsto_unitaryAngle_affineLine_zero (x v : Angles) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [zero_smul, add_zero] using h.tendsto 0

/-- The angles whose coordinates are weakly ordered by the chamber permutations. -/
def unitaryLieWeakAngleChamber (w : Orderings) : Set Angles :=
  {x | ∀ i, Monotone (fun k => x (i, w i k))}

omit [Fintype ι] in
/-- Weak ordering characterizes the closure of an ordered chamber. -/
theorem mem_closure_unitaryLieAngleChamber_iff (w : Orderings) (x : Angles) :
    x ∈ closure (unitaryLieAngleChamber w) ↔ x ∈ unitaryLieWeakAngleChamber w := by
  constructor
  · intro hx i a b hab
    have hsub : unitaryLieAngleChamber w ⊆ {y : Angles | y (i, w i a) ≤ y (i, w i b)} := by
      intro y hy
      exact (hy i).monotone hab
    change x ∈ {y : Angles | y (i, w i a) ≤ y (i, w i b)}
    exact closure_minimal hsub (isClosed_le (continuous_apply _) (continuous_apply _)) hx
  · intro hx
    let v : Angles := fun q => ((w q.1).symm q.2 : ℕ)
    have hv (t : ℝ) (ht : 0 < t) : x + t • v ∈ unitaryLieAngleChamber w := by
      intro i a b hab
      have hlt : v (i, w i a) < v (i, w i b) := by
        simpa [v] using (Nat.cast_lt.mpr hab : (a.val : ℝ) < b.val)
      exact add_lt_add_of_le_of_lt (hx i hab.le) (mul_lt_mul_of_pos_left hlt ht)
    have h : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0 : ℝ))
        (𝓝[unitaryLieAngleChamber w] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_unitaryAngle_affineLine_zero x v).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun t ht => hv t ht⟩
    exact mem_closure_iff_nhdsWithin_neBot.mpr h.neBot

private theorem eventually_unitaryAngle_line_preserves_lt (x v : Angles) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i a b, x (i, a) < x (i, b) →
      (x + t • v) (i, a) < (x + t • v) (i, b) := by
  simp only [Filter.eventually_all]
  intro i a b hab
  have hopen : IsOpen {y : Angles | y (i, a) < y (i, b)} :=
    isOpen_lt (continuous_apply _) (continuous_apply _)
  exact (tendsto_unitaryAngle_affineLine_zero x v).eventually (hopen.mem_nhds hab)

omit [Fintype ι] in
private theorem unitaryLieSimpleWall_pair_of_eq {i : ι} {k l : Fin n} {x : Angles}
    (hx : x ∈ unitaryLieSimpleWall i k l) {j : ι} {a b : Fin n} (hab : a ≠ b)
    (heq : x (j, a) = x (j, b)) :
    j = i ∧ (a = k ∧ b = l ∨ a = l ∧ b = k) := by
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨rfl, rfl, rfl⟩ := hx.2 j a b h heq
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hx.2 j b a h heq.symm
    exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Small displacements tangent to a simple wall stay on it and in the
closures of all chambers incident to the wall point. -/
theorem eventually_unitaryLieSimpleWall_tangentLine {i : ι} {k l : Fin n} {x v : Angles}
    (hx : x ∈ unitaryLieSimpleWall i k l) (hv : v (i, k) = v (i, l)) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ unitaryLieSimpleWall i k l ∧
      ∀ w : Orderings, x ∈ closure (unitaryLieAngleChamber w) →
        x + t • v ∈ closure (unitaryLieAngleChamber w) := by
  filter_upwards [eventually_unitaryAngle_line_preserves_lt x v] with t ht
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change x (i, k) + t * v (i, k) = x (i, l) + t * v (i, l)
    rw [hx.1, hv]
  · intro j a b hab heq
    apply hx.2 j a b hab
    rcases lt_trichotomy (x (j, a)) (x (j, b)) with h | h | h
    · exact ((ht j a b h).ne heq).elim
    · exact h
    · exact ((ht j b a h).ne heq.symm).elim
  · intro w hw
    rw [mem_closure_unitaryLieAngleChamber_iff] at hw ⊢
    intro j a b hab
    rcases eq_or_lt_of_le (hw j hab) with heq | hlt
    · by_cases hab' : a = b
      · simp [hab']
      rcases unitaryLieSimpleWall_pair_of_eq hx ((w j).injective.ne hab') heq with
        ⟨rfl, hk | hk⟩
      · simp only [hk.1, hk.2, Pi.add_apply, Pi.smul_apply, hx.1, hv, le_refl]
      · simp only [hk.1, hk.2, Pi.add_apply, Pi.smul_apply, hx.1, hv, le_refl]
    · exact (ht j _ _ hlt).le

/-- At a simple wall point in a chamber closure, one ray of the normal
line belongs locally to that chamber. -/
theorem exists_tendsto_unitaryLieSimpleWall_chamber_normal
    {i : ι} {k l : Fin n} (hkl : k < l) {x : Angles} (hx : x ∈ unitaryLieSimpleWall i k l)
    (w : Orderings) (hw : x ∈ closure (unitaryLieAngleChamber w)) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun t : ℝ => x + (t * c) • unitaryLieWallNormal i k l)
      (𝓝[>] (0 : ℝ)) (𝓝[unitaryLieAngleChamber w] x) := by
  let a := (w i).symm k
  let b := (w i).symm l
  let c : ℝ := if a < b then -1 else 1
  let N := unitaryLieWallNormal i k l
  refine ⟨c, by dsimp [c]; split <;> norm_num, ?_⟩
  have hweak := (mem_closure_unitaryLieAngleChamber_iff w x).mp hw
  have hline : Tendsto (fun t : ℝ => x + (t * c) • N) (𝓝 0) (𝓝 x) := by
    simpa only [smul_smul, smul_eq_mul] using tendsto_unitaryAngle_affineLine_zero x (c • N)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hline.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [(eventually_unitaryAngle_line_preserves_lt x (c • N)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))), eventually_mem_nhdsWithin] with
    t ht (hpos : 0 < t)
  intro j u v huv
  rcases lt_or_eq_of_le (hweak j huv.le) with hlt | heq
  · simpa only [smul_smul, smul_eq_mul] using ht j (w j u) (w j v) hlt
  obtain ⟨hji, hk⟩ := unitaryLieSimpleWall_pair_of_eq hx ((w j).injective.ne huv.ne) heq
  subst j
  rcases hk with hk | hk
  · have hu : u = a := by simpa [a] using congrArg (w i).symm hk.1
    have hv : v = b := by simpa [b] using congrArg (w i).symm hk.2
    have hab : a < b := by simpa only [hu, hv] using huv
    have hc : c = -1 := by simp [c, hab]
    simp only [hk.1, hk.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hx.1,
      unitaryLieWallNormal_left hkl, unitaryLieWallNormal_right hkl]
    linarith
  · have hu : u = b := by simpa [b] using congrArg (w i).symm hk.1
    have hv : v = a := by simpa [a] using congrArg (w i).symm hk.2
    have hba : b < a := by simpa only [hu, hv] using huv
    have hc : c = 1 := by simp [c, hba.not_gt]
    simp only [hk.1, hk.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hx.1,
      unitaryLieWallNormal_left hkl, unitaryLieWallNormal_right hkl]
    linarith

theorem unitaryAngle_eq_of_circlePoint_eq_of_mem_ball {x : Angles}
    (hx : x ∈ Metric.ball (0 : Angles) Real.pi) (i : ι) (a b : Fin n)
    (h : circlePoint (x (i, a)) = circlePoint (x (i, b))) : x (i, a) = x (i, b) := by
  have hnorm (u : Fin n) : |x (i, u)| < Real.pi :=
    (norm_le_pi_norm x (i, u)).trans_lt (by simpa [Metric.mem_ball] using hx)
  have him (u : Fin n) : ((x (i, u) : ℂ) * Complex.I).im = x (i, u) := by simp
  have ha := abs_lt.mp (hnorm a)
  have hb := abs_lt.mp (hnorm b)
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simpa only [him] using ha.1) (by simpa only [him] using ha.2.le)
    (by simpa only [him] using hb.1) (by simpa only [him] using hb.2.le) h
  simpa only [him] using congrArg Complex.im he

end

end Langlands.RealReductive
