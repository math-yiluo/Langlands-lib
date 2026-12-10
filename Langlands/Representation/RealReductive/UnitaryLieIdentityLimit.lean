import Langlands.Representation.RealReductive.UnitaryLieChamberCollisionJet
import Langlands.Representation.RealReductive.UnitaryLiePositiveChamberMass

/-! # The common full collision limit on the unitary Lie algebra -/

open Filter Function MeasureTheory Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Orderings" => UnitaryWeylGroup ι n

/-- Take the chamber ranks as coordinates, with rank `b` moved to rank `a`
in the indicated factor. Adjacent ranks give a point on a simple wall. -/
def unitaryLieAdjacentWallPoint (w : Orderings) (i : ι) (a b : Fin n) : Angles :=
  fun q =>
    let r := (w q.1).symm q.2
    (if q.1 = i ∧ r.val = b.val then a.val else r.val : ℕ)

omit [Fintype ι] in
theorem unitaryLieAdjacentWallPoint_mem (w : Orderings) (i : ι) {a b : Fin n}
    (hab : b.val = a.val + 1) :
    ∃ k l : Fin n, k < l ∧
      unitaryLieAdjacentWallPoint w i a b ∈ unitaryLieSimpleWall i k l ∧
      unitaryLieAdjacentWallPoint w i a b ∈ closure (unitaryLieAngleChamber w) ∧
      unitaryLieAdjacentWallPoint w i a b ∈
        closure (unitaryLieAngleChamber (w * unitaryLieWallSwap i a b)) := by
  let x := unitaryLieAdjacentWallPoint w i a b
  let s (j : ι) (r : Fin n) : ℕ := if j = i ∧ r.val = b.val then a.val else r.val
  have hrank (j : ι) (r : Fin n) : x (j, w j r) = (s j r : ℝ) := by
    simp [x, unitaryLieAdjacentWallPoint, s]
  have hmono (j : ι) : Monotone (s j) := by
    intro u v huv
    have huv' : u.val ≤ v.val := huv
    by_cases hj : j = i
    · by_cases hu : u.val = b.val <;> by_cases hv : v.val = b.val <;>
        simp only [s, hj, true_and, hu, hv, ite_true, ite_false] <;> omega
    · simpa only [s, hj, false_and, ite_false] using huv'
  have hweak : x ∈ unitaryLieWeakAngleChamber w := by
    intro j u v huv
    change x (j, w j u) ≤ x (j, w j v)
    rw [hrank, hrank]
    exact_mod_cast hmono j huv
  have hab' : a.val ≠ b.val := by omega
  have htied : x (i, w i a) = x (i, w i b) := by
    simp [hrank, s]
  have hswap (j : ι) (r : Fin n) :
      x (j, (w * unitaryLieWallSwap i a b) j r) = x (j, w j r) := by
    change x (j, w j (unitaryLieWallSwap i a b j r)) = _
    by_cases hj : j = i
    · subst j
      rw [unitaryLieWallSwap, Function.update_self]
      by_cases ha : r = a
      · subst r
        simpa only [Equiv.swap_apply_left] using htied.symm
      by_cases hb : r = b
      · subst r
        simpa only [Equiv.swap_apply_right] using htied
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    · rw [unitaryLieWallSwap, Function.update_of_ne hj]
      rfl
  have hweak' : x ∈ unitaryLieWeakAngleChamber (w * unitaryLieWallSwap i a b) := by
    intro j u v huv
    change x (j, (w * unitaryLieWallSwap i a b) j u) ≤ x (j, (w * unitaryLieWallSwap i a b) j v)
    rw [hswap, hswap]
    exact hweak j huv
  have hcl := (mem_closure_unitaryLieAngleChamber_iff w x).mpr hweak
  have hcl' := (mem_closure_unitaryLieAngleChamber_iff _ x).mpr hweak'
  have hpair (j : ι) (u v : Fin n) (huv : u ≠ v) (heq : x (j, u) = x (j, v)) :
      j = i ∧ (u = w i a ∧ v = w i b ∨ u = w i b ∧ v = w i a) := by
    let u' := (w j).symm u
    let v' := (w j).symm v
    have hne : u'.val ≠ v'.val := fun e => huv ((w j).symm.injective (Fin.ext e))
    change (↑(s j u') : ℝ) = ↑(s j v') at heq
    have he : s j u' = s j v' := by exact_mod_cast heq
    by_cases hj : j = i
    · subst j
      have hpos : (u'.val = a.val ∧ v'.val = b.val) ∨ (u'.val = b.val ∧ v'.val = a.val) := by
        by_cases hu : u'.val = b.val <;> by_cases hv : v'.val = b.val <;>
          simp only [s, true_and, hu, hv, ite_true, ite_false] at he <;> omega
      refine ⟨rfl, ?_⟩
      rcases hpos with h | h
      · exact Or.inl ⟨by simpa [u'] using congrArg (w i) (Fin.ext h.1),
          by simpa [v'] using congrArg (w i) (Fin.ext h.2)⟩
      · exact Or.inr ⟨by simpa [u'] using congrArg (w i) (Fin.ext h.1),
          by simpa [v'] using congrArg (w i) (Fin.ext h.2)⟩
    · exact (hne (by simpa [s, hj] using he)).elim
  rcases lt_or_gt_of_ne ((w i).injective.ne (fun e => hab' (congrArg Fin.val e))) with h | h
  · refine ⟨w i a, w i b, h, ⟨htied, ?_⟩, hcl, hcl'⟩
    intro j u v huv he
    rcases hpair j u v huv.ne he with ⟨rfl, h' | h'⟩
    · exact ⟨rfl, h'.1, h'.2⟩
    · rw [h'.1, h'.2] at huv
      exact (lt_asymm huv h).elim
  · refine ⟨w i b, w i a, h, ⟨htied.symm, ?_⟩, hcl, hcl'⟩
    intro j u v huv he
    rcases hpair j u v huv.ne he with ⟨rfl, h' | h'⟩
    · rw [h'.1, h'.2] at huv
      exact (lt_asymm huv h).elim
    · exact ⟨rfl, h'.1, h'.2⟩

omit [Fintype ι] in
private theorem smul_mem_closure_unitaryLieAngleChamber {w : Orderings} {x : Angles}
    (hx : x ∈ closure (unitaryLieAngleChamber w)) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ closure (unitaryLieAngleChamber w) := by
  rw [mem_closure_unitaryLieAngleChamber_iff] at hx ⊢
  intro i a b hab
  exact mul_le_mul_of_nonneg_left (hx i hab) ht

private theorem unitaryLieChamberCollisionValue_eq_adjacent
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) (w : Orderings) (i : ι) {a b : Fin n}
    (hab : b.val = a.val + 1) :
    unitaryLieChamberCollisionValue μ F w =
      unitaryLieChamberCollisionValue μ F (w * unitaryLieWallSwap i a b) := by
  let w' := w * unitaryLieWallSwap i a b
  let x := unitaryLieAdjacentWallPoint w i a b
  obtain ⟨k, l, hkl, hx, hw, hw'⟩ := unitaryLieAdjacentWallPoint_mem w i hab
  have htend : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add] using
      (tendsto_unitaryAngle_affineLine_zero 0 x).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlimit (u : Orderings) (hu : x ∈ closure (unitaryLieAngleChamber u)) :
      Tendsto (fun t : ℝ => unitaryLieChamberCollisionJet μ F u (t • x)) (𝓝[>] (0 : ℝ))
        (𝓝 (unitaryLieChamberCollisionValue μ F u)) := by
    have hray : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ))
        (𝓝[closure (unitaryLieAngleChamber u)] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, eventually_mem_nhdsWithin.mono fun _ (ht : 0 < _) =>
        smul_mem_closure_unitaryLieAngleChamber hu ht.le⟩
    exact (continuousWithinAt_unitaryLieChamberCollisionJet μ hF hS u
      (zero_mem_closure_unitaryLieAngleChamber u)).tendsto.comp hray
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t • x ∈ Metric.ball (0 : Angles) Real.pi :=
    htend.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)
  refine tendsto_nhds_unique_of_eventuallyEq (hlimit w hw) (hlimit w' hw') ?_
  filter_upwards [eventually_mem_nhdsWithin, hnear] with t (ht : 0 < t) hb
  have hx' : t • x ∈ unitaryLieSimpleWall i k l := by
    exact ⟨congrArg (t * ·) hx.1, fun j u v huv he =>
      hx.2 j u v huv (mul_left_cancel₀ ht.ne' he)⟩
  exact unitaryLieChamberCollisionJet_eq_of_simpleWall μ hF hS hkl hx' hb w w'
    (smul_mem_closure_unitaryLieAngleChamber hw ht.le)
    (smul_mem_closure_unitaryLieAngleChamber hw' ht.le)

private theorem unitaryWeylSubmonoid_top_of_adjacent (H : Submonoid Orderings)
    (h : ∀ i (a b : Fin n), b.val = a.val + 1 → unitaryLieWallSwap i a b ∈ H) :
    (⊤ : Submonoid Orderings) ≤ H := by
  rw [← Submonoid.pi_top (univ : Set ι), Submonoid.pi_le_iff]
  intro i
  apply Submonoid.map_le_of_le_comap
  cases n with
  | zero =>
    intro σ _
    rw [show σ = 1 from Subsingleton.elim _ _, Submonoid.mem_comap, map_one]
    exact H.one_mem
  | succ m =>
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ m, Submonoid.closure_le]
    rintro _ ⟨a, rfl⟩
    exact h i a.castSucc a.succ rfl

/-- The full collision derivative has the same limit at zero from every chamber. -/
theorem unitaryLieChamberCollisionValue_eq
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) (w w' : Orderings) :
    unitaryLieChamberCollisionValue μ F w = unitaryLieChamberCollisionValue μ F w' := by
  let f := unitaryLieChamberCollisionValue μ F
  let H : Submonoid Orderings :=
    { carrier := {u | ∀ v, f (v * u) = f v}
      one_mem' := fun v => by rw [mul_one]
      mul_mem' := fun {u u'} hu hu' v => by
        change f (v * (u * u')) = f v
        rw [← mul_assoc, hu' (v * u), hu v] }
  have htop := unitaryWeylSubmonoid_top_of_adjacent H fun i a b hab v =>
    (unitaryLieChamberCollisionValue_eq_adjacent μ hF hS v i hab).symm
  have hw : ∀ v, f (v * w) = f v := htop (Submonoid.mem_top w)
  have hw' : ∀ v, f (v * w') = f v := htop (Submonoid.mem_top w')
  simpa only [one_mul] using (hw 1).trans (hw' 1).symm

/-- The full regular-locus limit at the Lie algebra identity, with the
coefficient computed in a sign-aligned chamber. -/
theorem tendsto_unitaryLieCollisionDerivative
    (μ : Measure G) [μ.IsHaarMeasure] {c : ℝ} (hc : 0 < c)
    (hμ : HasTraceDensity ι n μ (unitaryMatrices ι n p) (unitaryLie ι n p) c)
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    Tendsto (collisionDerivative ι n (0 : Angles) (unitaryWeightedLieOrbital μ F))
      (𝓝[unitaryLieRegularAngles] 0)
      (𝓝 ((c : ℂ) * unitaryLiePositiveChamberTraceMass n p * F 0)) := by
  obtain ⟨w, θ, hw, hp⟩ := exists_unitaryLiePositiveAngles_mem_chamber p
  let f : TestFunction (E := A) ⊤ ℂ ⊤ := ⟨F, hF, hS, subset_univ _⟩
  have ht := tendsto_unitaryLiePositiveChamberMass μ w hw hp f
  rw [unitaryLiePositiveChamberMass_eq_compactRootDerivative μ hc hμ w hw hp] at ht
  have : NeBot (𝓝[unitaryLieAngleChamber w] (0 : Angles)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_unitaryLieAngleChamber w)
  have he : unitaryLieChamberCollisionValue μ F w =
      (c : ℂ) * unitaryLiePositiveChamberTraceMass n p * F 0 := by
    rw [mul_comm _ (F 0)]
    exact tendsto_nhds_unique (tendsto_unitaryLieChamberCollisionValue μ hF hS w) ht
  apply tendsto_unitaryLieRegularAngles_of_chambers
  intro u
  rw [← he, ← unitaryLieChamberCollisionValue_eq μ hF hS u w]
  exact tendsto_unitaryLieChamberCollisionValue μ hF hS u

end

end Langlands.RealReductive
