import Langlands.Geometry.FormalGroup.CartierSeriesFactor
import Langlands.Geometry.FormalGroup.CartierSeriesDetection
import Langlands.Geometry.FormalGroup.CartierSeriesTorsion
import Langlands.Geometry.FormalGroup.CartierNormRoots

/-! # Comparing Cartier series with trivial norms -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries
open ArtinHasse WittCovector Filter

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] {x y : C p R}

theorem Projectable.exists_pow_eq_one (hx : Projectable x) : ∃ n : ℕ, x^(p^n) = 1 := by
  obtain ⟨I, δ, ⟨m, hm⟩, hδ, ht⟩ := hx.tail
  have hp := (Fact.out : p.Prime).pos
  have hpr : (0 : ℚ) < p := by exact_mod_cast hp
  obtain ⟨n, hn, hmn⟩ := ((eventually_mesh_lt p (div_pos hδ hpr)).and
    (eventually_ge_atTop m)).exists
  refine ⟨n, ?_⟩
  apply ext
  intro q
  rw [coeff_one]
  by_cases hq : q = 0
  · subst q
    have he := coeff_pow_prime_pow x n (q := 0) le_rfl (by simpa using hpr)
    simpa [hx.one] using he
  rw [ite_eq_right hq]
  by_contra h
  have hqp : q < p := lt_of_not_ge fun e => h (coeff_of_ge _ e)
  have hq' := lt_of_le_of_ne (allowed_of_ne h).1 (Ne.symm hq)
  have hs : (p : ℚ)^n * (q * mesh p n) = q := by unfold mesh; field_simp
  have hlt : q * mesh p n < δ := by
    apply lt_trans (mul_lt_mul_of_pos_right hqp (mesh_pos p n))
    exact (lt_div_iff₀' hpr).mp hn
  have hi := ht _ (mul_pos hq' (mesh_pos p n)) hlt
  have he := Ideal.pow_mem_pow hi m
  rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at he
  have hb : m ≤ p^n := hmn.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have ha := coeff_pow_prime_pow x n (mul_pos hq' (mesh_pos p n)).le (hs.trans_lt hqp)
  rw [hs, pow_eq_zero_of_le hb he] at ha
  exact h ha

variable (k : Type*) [Field k] [CharP k p] [Algebra k R]

/-- Extend weights on exponents from the ground field to the coefficient ring. -/
def Weight.extend (R : Type*) [CommRing R] [Algebra k R] (w : Weight p k) : Weight p R where
  val q := algebraMap k R (w.val q)
  zero := by rw [w.zero, map_one]
  add hi hj := by rw [w.add hi hj, map_mul]

/-- All compatible systems of scalings with zero Teichmüller sums at each
level give trivial products of the scaled series. -/
def NormOne (x : C p R) : Prop :=
  ∀ (d : ℕ) (r : Fin d → ℕ → k) (hr : ∀ t i, (r t (i+1))^p = r t i),
    (∀ i, (∑ t, WittVector.teichmuller p (r t i)) = 0) →
    ∏ t, scale (Weight.extend k R (Weight.ofRoots p (r t) (hr t))) x = 1

variable {k}

omit [CharP R p] [CharP k p] in
theorem NormOne.mul (hx : NormOne k x) (hy : NormOne k y) : NormOne k (x*y) := by
  intro d r hr hz
  simp only [map_mul, Finset.prod_mul_distrib, hx d r hr hz, hy d r hr hz, one_mul]

omit [CharP R p] [CharP k p] in
theorem NormOne.pow (hx : NormOne k x) (n : ℕ) : NormOne k (x^n) := by
  intro d r hr hz
  simp only [map_pow, Finset.prod_pow, hx d r hr hz, one_pow]

omit [CharP R p] in
theorem Projectable.pow (hx : Projectable x) (n : ℕ) : Projectable (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact unit p R
  | succ n ih => rw [pow_succ]; exact ih.mul hx

section Closed
variable [PerfectRing k p] [IsAlgClosed k]

omit [CharP R p] in
theorem NormOne.trivial (hx : NormOne k x) : HasTrivialNorms x (RingHom.id R) := by
  intro s hs hsp ha hne
  obtain ⟨d, hd, r, hr, hfix, hz⟩ := exists_norm_roots p k k s hs hsp ha hne
  refine ⟨d, by simpa using hd.map (algebraMap k R), _, hx d r hr hz, fun t => ?_⟩
  let w := Weight.extend k R (Weight.ofRoots p (r t) (hr t))
  refine ⟨w.val, w.zero, ?_, fun q => coeff_scale w x q⟩
  change algebraMap k R _ = 1
  rw [hfix t, map_one]

theorem NormOne.eq_of_project_eq (hx : NormOne k x) (hy : NormOne k y)
    (px : Projectable x) (py : Projectable y) (he : px.project = py.project) : x = y := by
  obtain ⟨n, hn⟩ := py.exists_pow_eq_one
  have hp := pow_pos (Fact.out : p.Prime).pos n
  let z := y^(p^n-1)
  have pz : Projectable z := py.pow _
  have hz : y*z = 1 := by unfold z; rw [← pow_succ', Nat.sub_add_cancel hp, hn]
  have he' : (px.mul pz).project = 0 := by
    rw [px.project_mul pz, he, ← py.project_mul pz]
    generalize_proofs h
    revert h
    rw [hz]
    exact fun _ => Projectable.project_one p R
  have h1 := (px.mul pz).eq_one_of_project_eq_zero he' (RingHom.id R) (AddMonoidHom.id R)
    (fun _ _ => rfl) (fun _ => rfl) (hx.mul (hy.pow (p^n-1))).trivial
  calc
    x = x * (y*z) := by rw [hz, mul_one]
    _ = y := by rw [mul_left_comm, h1, mul_one]

end Closed

variable (k p)

omit [CharP R p] [CharP k p] in
private theorem scale_mono (j : ℕ) (a : R) (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) :
    scale (Weight.extend k R (Weight.ofRoots p r hr)) (monomial _ (Diagonal.exponent_allowed p j) a) =
      ((constant p R).comp (algebraMap k R)) (r j) * monomial _ (Diagonal.exponent_allowed p j) a := by
  have hw : (Weight.ofRoots p r hr).val (Diagonal.exponent p j) = r j ^ (1 : ℕ) :=
    Weight.ofRoots_val r hr (Diagonal.exponent_pos p j).le (by simpa using Diagonal.exponent_spec p j)
  change _ = monomial 0 (allowed_zero p) (algebraMap k R (r j)) * _
  rw [monomial_mul]
  apply ext
  intro q
  rw [coeff_scale, coeff_monomial, coeff_monomial, zero_add]
  by_cases h : q = Diagonal.exponent p j
  · subst q
    simp [Weight.extend, hw]
  simp [h]

omit [CharP k p] in
theorem normOne_ahFactor (j : ℕ) (a : R) : NormOne k (ahFactor p j a) := by
  intro d r hr hz
  let t := monomial _ (Diagonal.exponent_allowed p j) a
  have ht : IsNilpotent t := ⟨_, mono_cutoff p j a⟩
  have he : TeichmullerRelation p Finset.univ (fun i => r i j) := hz j
  have hl := he.map_mul ((constant p R).comp (algebraMap k R)) t
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    (hl.prod_value (reduce p (C p R)) (fun _ _ => show IsNilpotent (_ * t) from ⟨p^(j+1), by rw [mul_pow, show t^(p^(j+1)) = 0 from mono_cutoff p j a, mul_zero]⟩))
  let f := scale (Weight.extend k R (Weight.ofRoots p (r i) (hr i)))
  change f.toRingHom (value (reduce p (C p R)) t) = _
  rw [map_value _ _ ht, comp_reduce]
  exact congrArg (value _) (scale_mono p k j a (r i) (hr i))

variable {k p} {ι : Type*}

omit [CharP R p] [CharP k p] in
theorem NormOne.prod (s : Finset ι) (f : ι → C p R) (hf : ∀ i, NormOne k (f i)) :
    NormOne k (∏ i ∈ s, f i) := by
  intro d r hr hz
  simp only [map_prod]
  rw [Finset.prod_comm]
  exact Finset.prod_eq_one fun i _ => hf i d r hr hz

omit [CharP R p] in
theorem Projectable.prod (s : Finset ι) (f : ι → C p R) (hf : ∀ i, Projectable (f i)) :
    Projectable (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact unit p R
  | @insert a s ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih

theorem Projectable.project_prod (s : Finset ι) (f : ι → C p R) (hf : ∀ i, Projectable (f i)) :
    (prod s f hf).project = ∑ i ∈ s, (hf i).project := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [← ih, ← (hf a).project_mul]

end Langlands.DieudonneCovectors.CartierSeries
