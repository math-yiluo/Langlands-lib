import Langlands.Stabilization.Local.WeightedPadic.PacketAsymptotics
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.FiniteFunctionUniqueness

/-! # Assembly of ordinary Plancherel summands in the truncated kernel -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

section Lattice
open HarishChandraSchwartz
variable {Λ : Type} [AddCommGroup Λ]

private theorem diff_add (t : Λ) (a : ℂ) (p q : Λ → ℂ) :
    diff t a (p + q) = diff t a p + diff t a q := by
  funext x
  simp only [Pi.add_apply, diff]
  ring

private theorem diff_comm (t s : Λ) (a b : ℂ) (p : Λ → ℂ) :
    diff t a (diff s b p) = diff s b (diff t a p) := by
  funext x
  simp only [diff, add_assoc, add_comm t s]
  ring

private theorem iterate_diff_zero (t : Λ) (n : ℕ) : (diff t 1)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [diff]

private theorem iterate_diff_add (t : Λ) (n : ℕ) (p q : Λ → ℂ) :
    (diff t 1)^[n] (p + q) = (diff t 1)^[n] p + (diff t 1)^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, diff_add]

private theorem polynomial_add {p q : Λ → ℂ} (hp : PolynomialPart p) (hq : PolynomialPart q) :
    PolynomialPart (p + q) := by
  intro t
  obtain ⟨m, hm⟩ := hp t
  obtain ⟨n, hn⟩ := hq t
  refine ⟨m + n, ?_⟩
  rw [iterate_diff_add, Function.iterate_add_apply, Function.iterate_add_apply, hn,
    iterate_diff_zero, add_zero, ← Function.iterate_add_apply, Nat.add_comm,
    Function.iterate_add_apply, hm, iterate_diff_zero]

private abbrev Shifts (Λ : Type) := List (Λ × {a : ℂ // a ≠ 1})

private theorem elim_zero (l : Shifts Λ) : eliminate l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change eliminate l (diff b.1 b.2 0) = 0
    have h : diff b.1 b.2 0 = 0 := by funext x; simp [diff]
    rw [h, ih]

private theorem elim_add (l : Shifts Λ) (p q : Λ → ℂ) :
    eliminate l (p + q) = eliminate l p + eliminate l q := by
  induction l generalizing p q with
  | nil => rfl
  | cons b l ih =>
    change eliminate l (diff b.1 b.2 (p + q)) = _
    rw [diff_add, ih]
    rfl

private theorem elim_diff (l : Shifts Λ) (t : Λ) (a : ℂ) (p : Λ → ℂ) :
    eliminate l (diff t a p) = diff t a (eliminate l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    change eliminate l (diff b.1 b.2 (diff t a p)) = _
    rw [diff_comm, ih]
    rfl

private theorem elim_comm (l r : Shifts Λ) (p : Λ → ℂ) :
    eliminate l (eliminate r p) = eliminate r (eliminate l p) := by
  induction r generalizing p with
  | nil => rfl
  | cons b r ih =>
    change eliminate l (eliminate r (diff b.1 b.2 p)) = _
    rw [ih, elim_diff]
    rfl

private theorem elim_sum_two {p q : Λ → ℂ} (hp : ∃ l, eliminate l p = 0)
    (hq : ∃ l, eliminate l q = 0) : ∃ l, eliminate l (p + q) = 0 := by
  obtain ⟨l, hl⟩ := hp
  obtain ⟨r, hr⟩ := hq
  refine ⟨l ++ r, ?_⟩
  have happ : eliminate (l ++ r) (p + q) = eliminate r (eliminate l (p + q)) :=
    List.foldl_append
  rw [happ, elim_add, hl, zero_add, elim_comm, hr, elim_zero]

private theorem elim_sum {I : Type} (s : Finset I) (p : I → Λ → ℂ)
    (h : ∀ i, ∃ l, eliminate l (p i) = 0) : ∃ l, eliminate l (∑ i ∈ s, p i) = 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨[], rfl⟩
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact elim_sum_two (h i) ih

private theorem elim_repeat (t : Λ) (a : {a : ℂ // a ≠ 1}) (n : ℕ) (p : Λ → ℂ) :
    eliminate (List.replicate n (t, a)) p = (diff t a)^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply]
    exact ih _

variable {d : ℕ}

private theorem iterate_char_eval (Y : Λ →+ (Fin d → ℂ)) (χ : AddChar Λ ℂ)
    (Q : MvPolynomial (Fin d) ℂ) (t : Λ) (n : ℕ) (x : Λ) :
    (diff t (χ t))^[n] (fun y => χ y * MvPolynomial.eval (Y y) Q) x =
      χ t ^ n * χ x * MvPolynomial.eval (Y x) ((coordinateDifference (Y t) ^ n) Q) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ' (coordinateDifference (Y t)),
      Module.End.mul_apply, eval_coordinateDifference]
    simp only [diff, ih, map_add, AddChar.map_add_eq_mul, pow_succ]
    ring

private theorem char_eval_zero (Y : Λ →+ (Fin d → ℂ)) (χ : AddChar Λ ℂ)
    (Q : MvPolynomial (Fin d) ℂ) (t : Λ) :
    (diff t (χ t))^[Q.totalDegree + 1] (fun y => χ y * MvPolynomial.eval (Y y) Q) = 0 := by
  funext x
  rw [iterate_char_eval, eval_pow_coordinateDifference_eq_zero _ _ (Nat.lt_succ_self _), mul_zero]
  rfl

private theorem char_eval_elim (Y : Λ →+ (Fin d → ℂ)) (χ : AddChar Λ ℂ)
    (Q : MvPolynomial (Fin d) ℂ) (h : χ ≠ 1) :
    ∃ l, eliminate l (fun y => χ y * MvPolynomial.eval (Y y) Q) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, χ t ≠ 1 := by
    by_contra! he
    exact h (AddChar.ext _ _ fun t => he t)
  refine ⟨List.replicate (Q.totalDegree + 1) (t, ⟨χ t, ht⟩), ?_⟩
  rw [elim_repeat]
  exact char_eval_zero Y χ Q t

private theorem expansion_limit {v : Λ} {J : ℕ → Λ → ℂ} {z : ℂ}
    (h : LatticeExpansion v J z) : HasSpectralLimit v J z := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨d, Y, p, n, χ, Q, hp, hχ, ht⟩ := he k
  let r := fun (i : Fin n) (y : Λ) => χ i y * MvPolynomial.eval (Y y) (Q i)
  refine ⟨fun y => MvPolynomial.eval (Y y) p, ∑ i, r i, ?_, ?_,
    elim_sum _ r (fun i => char_eval_elim Y _ _ (hχ i)), ?_⟩
  · intro t
    exact ⟨p.totalDegree + 1, by simpa using char_eval_zero Y 1 p t⟩
  · simpa only [map_zero] using hp
  · intro x
    simpa only [Finset.sum_apply, r] using ht x

private theorem limit_add {v : Λ} {J J' : ℕ → Λ → ℂ} {z z' : ℂ}
    (hj : HasSpectralLimit v J z) (hj' : HasSpectralLimit v J' z') :
    HasSpectralLimit v (fun k x => J k x + J' k x) (z + z') := by
  obtain ⟨c, hc, h⟩ := hj
  obtain ⟨c', hc', h'⟩ := hj'
  refine ⟨_, hc.add hc', fun k => ?_⟩
  obtain ⟨p, r, hp, hp0, hr, ht⟩ := h k
  obtain ⟨p', r', hp', hp0', hr', ht'⟩ := h' k
  refine ⟨p + p', r + r', polynomial_add hp hp', ?_, elim_sum_two hr hr', fun x => ?_⟩
  · simp only [Pi.add_apply, hp0, hp0']
  · have hs := (ht x).add (ht' x)
    rw [add_zero] at hs
    apply hs.congr'
    filter_upwards with n
    simp only [Pi.add_apply]
    ring

private theorem limit_sum {I : Type} (s : Finset I) {v : Λ} (J : I → ℕ → Λ → ℂ)
    (z : I → ℂ) (h : ∀ i, HasSpectralLimit v (J i) (z i)) :
    HasSpectralLimit v (fun k x => ∑ i ∈ s, J i k x) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, tendsto_const_nhds, fun _ =>
      ⟨0, 0, fun _ => ⟨0, rfl⟩, rfl, ⟨[], rfl⟩, fun _ => by simp⟩⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact limit_add (h i) ih

end Lattice

section Descent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

private theorem split_sum {n : ℕ} (s : Finset (Fin n))
    (a b : Fin n → Distribution (rationalPoints X.G))
    (τ : Distribution (rationalPoints X.G))
    (h : ∀ j, b j = τ ∨ a j ∈ properTerms X) :
    ∃ w : Distribution (rationalPoints X.G), ∀ f, ∃ r ∈ properTerms X, ∀ g,
      (∑ j ∈ s, star (a j g) * b j f) = star (w g) * τ f + star (r g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => ⟨0, (properTerms X).zero_mem, fun _ => by simp⟩⟩
  | @insert j s hj ih =>
    obtain ⟨w, hw⟩ := ih
    rcases h j with hb | ha
    · refine ⟨a j + w, fun f => ?_⟩
      obtain ⟨r, hr, e⟩ := hw f
      refine ⟨r, hr, fun g => ?_⟩
      rw [Finset.sum_insert hj, hb, e, LinearMap.add_apply, star_add, add_mul, add_assoc]
    · refine ⟨w, fun f => ?_⟩
      obtain ⟨r, hr, e⟩ := hw f
      refine ⟨star (b j f) • a j + r,
        (properTerms X).add_mem ((properTerms X).smul_mem _ ha) hr, fun g => ?_⟩
      rw [Finset.sum_insert hj, e, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, star_add, star_mul, star_star, add_left_comm]

private theorem fiber_split (D : Fiber.{u} X) (t : D.T) :
    ∃ w : Distribution (rationalPoints X.G), ∀ f, ∃ b ∈ properTerms X, ∀ h,
      D.pair t h f = star (w h) *
        (D.τ t).trace (D.L.L.chart.constantTest X.D.ω X.D.continuous f) + star (b h) := by
  obtain ⟨n, a, b, he, hd⟩ := D.tensor t
  let τ := (D.τ t).trace.comp (D.L.L.chart.constantTest X.D.ω X.D.continuous)
  obtain ⟨w, hw⟩ := split_sum (X := X) Finset.univ a b τ
    (fun j => (hd j).imp_right fun hj => Submodule.subset_span hj)
  refine ⟨w, fun f => ?_⟩
  obtain ⟨r, hr, e⟩ := hw f
  exact ⟨r, hr, fun h => (he h f).trans (e h)⟩

private def asBlock (D : Fiber.{u} X) : Block.{u} X where
  T := D.T
  dm := D.dm
  M := D.M
  L := D.L
  admissible := D.admissible
  τ := D.τ
  weight := fun t => (fiber_split D t).choose
  pair := D.pair
  continuous := D.continuous
  split := fun t => (fiber_split D t).choose_spec

end Descent

section Assembly
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

private theorem truncated_sum {I : Type} (P : I → Projection X) (s : Finset I)
    {S : Subgroup (rationalPoints X.G)} (le : S ≤ fixedCenter X)
    (m : OrbitMeasure X.D.dg S) (h f : SchwartzBruhat (rationalPoints X.G))
    (κ : LeftQuotient S → ℂ) (e : ∀ y, h y = ∑ i ∈ s, (P i).value h y)
    (hi : ∀ i q, Integrable (packetKernel X (P i) h f (leftQuotientProjection le q)) X.D.dg)
    (ho : ∀ i, Integrable (fun q => κ q *
      ∫ y, packetKernel X (P i) h f (leftQuotientProjection le q) y ∂X.D.dg) m.ν) :
    truncated X le m h f κ = ∑ i ∈ s, ∫ q, κ q *
      (∫ y, packetKernel X (P i) h f (leftQuotientProjection le q) y ∂X.D.dg) ∂m.ν := by
  unfold truncated
  rw [← integral_finsetSum s (fun i _ => ho i)]
  apply integral_congr_ae
  filter_upwards with q
  rw [← Finset.mul_sum, ← integral_finsetSum s (fun i _ => hi i q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [ellipticKernel, packetKernel, e y, star_sum, Finset.sum_mul]

end Assembly

set_option maxHeartbeats 2000000 in
/-- Resolve the first test, distribute both integrals, and assemble all the
spectral families over the finite set of contributing ordinary summands. -/
theorem packetReduction : PacketReduction.{u} := by
  intro resolution estimate F _ _ _ _ _ X hX
  obtain ⟨I, P, hP, hsum⟩ := resolution X
  obtain ⟨S, le, m, hc, Λ, add, v, κ, hκ, hp⟩ := estimate X hX
  choose n D hD using fun i => hp (P i) (hP i)
  let B := fun j : Σ i, Fin (n i) => asBlock (D j.1 j.2)
  refine ⟨S, le, m, hc, Λ, add, v, κ, _, B, hκ, fun h => ?_⟩
  obtain ⟨s, hs, e⟩ := hsum h
  refine ⟨s.sigma (fun i => (Finset.univ : Finset (Fin (n i)))), fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨i, j⟩ hj t
    have hi : i ∉ s := fun hi => hj (Finset.mem_sigma.mpr ⟨hi, Finset.mem_univ _⟩)
    exact (hD i h f).2.2.1 (hs i hi) j t
  · let J := fun i k x => ∫ q, κ k x q *
      (∫ y, packetKernel X (P i) h f (leftQuotientProjection le q) y ∂X.D.dg) ∂m.ν
    let z := fun i => ∑ j, ∫ t, (D i j).pair t h f ∂(D i j).dm
    have he : (fun k x => truncated X le m h f (κ k x)) = fun k x => ∑ i ∈ s, J i k x := by
      funext k x
      exact truncated_sum P s le m h f (κ k x) e (fun i => (hD i h f).1)
        (fun i => (hD i h f).2.1 k x)
    rw [he, Finset.sum_sigma]
    exact limit_sum s J z fun i => expansion_limit (hD i h f).2.2.2

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
