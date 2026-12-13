import Langlands.Geometry.FormalGroup.CovectorFiltration
import Langlands.Geometry.FormalGroup.CovectorTensorCoordinates
import Mathlib.RingTheory.Noetherian.Nilpotent

noncomputable section
open Filter Module TensorProduct
namespace Langlands.WittCovector.Expansion
open Full

universe u
variable {ι : Type*} {k K A : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] (b : Basis ι k K)

local notation "inc" => (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)

private def extend (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra k A]
    (B : TailBound A) : TailBound (K ⊗[k] A) where
  ideal := B.ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)
  start := B.start
  exponent := B.exponent
  nilpotent := by rw [← Ideal.map_pow, B.nilpotent, Ideal.map_bot]

private theorem extend_step (B : TailBound A) :
    (extend k K B).step = extend k K B.step := by
  simp only [extend, TailBound.step, Ideal.map_pow]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [PerfectRing K p]
    [CharP A p] [CharP (K ⊗[k] A) p]

/-- The basis term obtained by extending the coefficients and multiplying by a Teichmüller lift. -/
def term (i : ι) (x : Full p A) : Full p (K ⊗[k] A) :=
  WittVector.teichmuller p (b i) • Full.map inc x

/-- A coordinatewise converging expansion with a uniform tail bound on its components. -/
structure Represents (x : ι → Full p A) (y : Full p (K ⊗[k] A)) : Prop where
  sparse : Sparse x
  sum : SumsTo (fun i => term b i (x i)) y

variable {b} {x x' : ι → Full p A} {y y' : Full p (K ⊗[k] A)}

theorem sparse_term (b : Basis ι k K) (h : Sparse x) : Sparse (fun i => term b i (x i)) :=
  (h.map inc).smul (fun i => WittVector.teichmuller p (b i))

theorem Represents.add (h : Represents b x y) (g : Represents b x' y') :
    Represents b (fun i => x i + x' i) (y + y') := by
  refine ⟨h.sparse.add g.sparse, ?_⟩
  simpa only [term, map_add, smul_add] using h.sum.add g.sum (sparse_term b h.sparse)
    (sparse_term b g.sparse)

theorem Represents.neg (h : Represents b x y) : Represents b (fun i => -x i) (-y) := by
  refine ⟨h.sparse.neg, ?_⟩
  simpa only [term, map_neg, smul_neg] using h.sum.neg (sparse_term b h.sparse)

theorem Represents.map {D : Type u} [CommRing D] [Algebra k D] [CharP D p]
    [CharP (K ⊗[k] D) p] (h : Represents b x y) (f : A →ₐ[k] D) :
    Represents b (fun i => Full.map f (x i))
      (Full.map (Algebra.TensorProduct.map (AlgHom.id k K) f) y) := by
  let g : K ⊗[k] A →ₐ[K] K ⊗[k] D :=
    { (Algebra.TensorProduct.map (AlgHom.id k K) f).toRingHom with
      commutes' := by
        intro t
        change Algebra.TensorProduct.map (AlgHom.id k K) f (t ⊗ₜ[k] (1 : A)) = t ⊗ₜ[k] (1 : D)
        simp }
  have he (i : ι) : Full.map g (term b i (x i)) = term b i (Full.map f (x i)) := by
    rw [term, term, map_smul]
    congr 1
  refine ⟨h.sparse.map f, ?_⟩
  have hs := h.sum.map g
  simp only [he] at hs
  exact hs

theorem represents_finset (b : Basis ι k K) (x : ι → Full p A) (s : Finset ι) [DecidableEq ι] :
    Represents b (fun i => if i ∈ s then x i else 0) (∑ i ∈ s, term b i (x i)) := by
  have hb : ∃ B : TailBound A, ∀ i ∈ s, B.Contains (x i).coeff := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨⊥,0,0,by simp⟩, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨C,hC⟩ := (x i).exists_tailBound
      refine ⟨B.merge C, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact B.merge_contains_right hC
      · exact B.merge_contains_left (hB j hj)
  obtain ⟨B,hB⟩ := hb
  refine ⟨⟨⟨B,fun i => ?_⟩,fun j => ?_⟩,fun j => ?_⟩
  · split
    · exact hB i ‹_›
    · exact fun _ _ => Ideal.zero_mem _
  · exact eventually_cofinite.mpr (s.finite_toSet.subset fun i hi => by
      by_contra hn
      exact hi (by simp [show i ∉ s from hn]))
  · filter_upwards [eventually_ge_atTop s] with t ht
    congr 1
    rw [← Finset.sum_subset ht (f := fun i => term b i (if i ∈ s then x i else 0))
      (by intros i _ hi; simp [hi, term])]
    exact Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]

theorem Represents.sum_eq (h : Represents b x y) (s : Finset ι) (hs : ∀ i ∉ s, x i = 0) :
    ∑ i ∈ s, term b i (x i) = y := by
  classical
  have he : (fun i => if i ∈ s then x i else 0) = x := by
    funext i
    split
    · rfl
    · exact (hs i ‹_›).symm
  have g := represents_finset b x s
  rw [he] at g
  exact g.sum.unique h.sum

private theorem term_bound (b : Basis ι k K) {B : TailBound A}
    (hx : ∀ i, B.Contains (x i).coeff) (i : ι) :
    (extend k K B).Contains (term b i (x i)).coeff :=
  smul_contains _ (x := Full.map inc (x i)) fun j hj => Ideal.mem_map_of_mem inc (hx i j hj)

variable [Nontrivial (K ⊗[k] A)]

private theorem layer {B : TailBound A} (h : Represents b x y)
    (hx : ∀ i, B.Contains (x i).coeff) {j : ℕ} (hj : B.step.start ≤ j)
    {c : Basis ι k K} (hc : ∀ i, c i =
      (inverseFrobeniusIter p K j (WittVector.teichmuller p (b i))).coeff 0) :
    ∀ᶠ s : Finset ι in atTop, Ideal.Quotient.mk (extend k K B.step).ideal (y.coeff j) =
      Ideal.Quotient.mk (extend k K B.step).ideal (∑ i ∈ s, c i ⊗ₜ[k] (x i).coeff j) := by
  filter_upwards [h.sum j] with s hs
  rw [← extend_step, ← hs, sum_mod_step (term_bound b hx) hj, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (extend k K B).Contains (Full.map inc (x i)).coeff :=
    fun t ht => Ideal.mem_map_of_mem inc (hx i t ht)
  rw [term, smul_mod_step hm _ hj, hc, Full.map_coeff, Algebra.TensorProduct.includeRight_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The only expansion of zero has all components zero. -/
theorem Represents.zero (h : Represents b x 0) (i : ι) : x i = 0 := by
  classical
  obtain ⟨B,hb⟩ := h.sparse.bound
  have aux (n : ℕ) : ∀ a, (TailBound.step^[n] B).Contains (x a).coeff := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro a j hj
      obtain ⟨c,hc⟩ := twistedBasis b p j
      obtain ⟨s,hs,ha⟩ := ((layer h ih hj hc).and (eventually_ge_atTop ({a} : Finset ι))).exists
      rw [Full.coeff_zero, map_zero] at hs
      have hm := Ideal.Quotient.eq_zero_iff_mem.mp hs.symm
      rw [← coord_sum c (show a ∈ s from ha (Finset.mem_singleton_self a)) (fun l => (x l).coeff j)]
      exact coord_mem c hm a
  obtain ⟨n,hs,hi⟩ := B.eventually_step
  ext j
  have hj := aux n i j (by rw [hs]; exact Nat.zero_le _)
  rwa [hi, Ideal.mem_bot, ← Full.coeff_zero (p := p) (R := A) j] at hj

private theorem exists_bounded (b : Basis ι k K) (B : TailBound A) (n : ℕ)
    (hs : (TailBound.step^[n] B).start = 0) (hi : (TailBound.step^[n] B).ideal = ⊥)
    (y : Full p (K ⊗[k] A)) (hy : (extend k K B).Contains y.coeff) :
    ∃ x, Represents b x y := by
  classical
  induction n generalizing B y with
  | zero =>
    change B.start = 0 at hs
    change B.ideal = ⊥ at hi
    have he : y = 0 := by
      ext j
      have hj := hy j (show B.start ≤ j by omega)
      simpa only [extend, hi, Ideal.map_bot, Ideal.mem_bot, Full.coeff_zero] using hj
    subst y
    refine ⟨fun _ => 0, ⟨⟨B, fun _ _ _ => Ideal.zero_mem _⟩, fun _ => by simp⟩, fun _ => ?_⟩
    simp [term]
  | succ n ih =>
    choose c hc using twistedBasis b p
    have ha (i : ι) : B.Contains (fun j => coord (c j) i (y.coeff j)) :=
      fun j hj => coord_mem (c j) (hy j hj) i
    let a : ι → Full p A := fun i => ⟨fun j => coord (c j) i (y.coeff j), B, ha i⟩
    have hb : ∀ i, B.Contains (a i).coeff := ha
    have hsp : Sparse a := ⟨⟨B, hb⟩, fun j => coord_finite (c j) _⟩
    obtain ⟨z,hz⟩ := (sparse_term b hsp).sumsTo
    have hr : Represents b a z := ⟨hsp,hz⟩
    have hd : (extend k K B.step).Contains (y - z).coeff := by
      rw [← extend_step]
      refine sub_step hy (hz.contains (term_bound b hb)) fun j hj => ?_
      obtain ⟨s,he,hf⟩ := ((layer hr hb hj (hc j)).and (sum_coord (c j) (y.coeff j))).exists
      rw [extend_step, he]
      exact congrArg _ hf.symm
    obtain ⟨x,hx⟩ := ih B.step hs hi (y-z) hd
    exact ⟨_, by simpa only [sub_add_cancel] using hx.add hr⟩

/-- Existence of an expansion for arbitrary perfect extensions over a Noetherian algebra. -/
theorem exists_represents [IsNoetherianRing A] (b : Basis ι k K) (y : Full p (K ⊗[k] A)) :
    ∃ x, Represents b x y := by
  obtain ⟨C,hC⟩ := y.exists_tailBound
  obtain ⟨m,hm⟩ := IsNoetherianRing.isNilpotent_nilradical A
  let B : TailBound A := ⟨nilradical A, C.start, m, by rw [pow_succ, hm, zero_mul]; rfl⟩
  obtain ⟨n,hs,hi⟩ := B.eventually_step
  refine exists_bounded b B n hs hi y fun j hj => ?_
  have hz : IsNilpotent (y.coeff j) := by
    refine ⟨C.exponent + 1, ?_⟩
    have hy := Ideal.pow_mem_pow (hC j hj) (C.exponent + 1)
    rwa [C.nilpotent, Ideal.mem_bot] at hy
  obtain ⟨s,he⟩ := (sum_coord b (y.coeff j)).exists
  rw [← he]
  refine Ideal.sum_mem _ fun i _ => ?_
  have ha := Ideal.mem_map_of_mem inc (mem_nilradical.mpr (coord_nilpotent b p hz i))
  simpa only [extend, B, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul] using (Ideal.mul_mem_left _ (b i ⊗ₜ[k] (1 : A)) ha)

end Langlands.WittCovector.Expansion
