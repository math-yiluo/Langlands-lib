import Langlands.Representation.Plancherel.RationalUnramifiedDensity

/-! # Functions on the unramified parameter torus given by finite Laurent polynomials -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Plancherel (finiteLaurentEvaluation finiteLaurentEvaluation_single
  finiteLaurent_eq_zero_of_eval_on_open)

variable {r : ℕ}

/-- On the set `S` of the parameter torus `(ℂˣ)ʳ`, the function `f` is the evaluation of one
finite Laurent polynomial. -/
def IsFiniteLaurentOn (S : Set (Fin r → ℂˣ)) (f : (Fin r → ℂˣ) → ℂ) : Prop :=
  ∃ p : AddMonoidAlgebra ℂ (Fin r → ℤ), ∀ z ∈ S, f z = finiteLaurentEvaluation z p

/-- Two finite Laurent polynomials with the same values on a nonempty open set are equal. -/
theorem finiteLaurent_eq_of_eqOn_open {S : Set (Fin r → ℂˣ)} (hS : IsOpen S) (hne : S.Nonempty)
    {p q : AddMonoidAlgebra ℂ (Fin r → ℤ)}
    (h : ∀ z ∈ S, finiteLaurentEvaluation z p = finiteLaurentEvaluation z q) : p = q :=
  sub_eq_zero.mp (finiteLaurent_eq_zero_of_eval_on_open (p - q) hS hne fun z hz => by
    rw [map_sub, h z hz, sub_self])

/-- Evaluation at a permuted parameter is evaluation of the polynomial with permuted
exponents. -/
theorem finiteLaurentEvaluation_comp_perm (π : Equiv.Perm (Fin r)) (z : Fin r → ℂˣ)
    (p : AddMonoidAlgebra ℂ (Fin r → ℤ)) :
    finiteLaurentEvaluation (z ∘ π) p =
      finiteLaurentEvaluation z (AddMonoidAlgebra.mapDomain (fun e => e ∘ π.symm) p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, hp, hq, AddMonoidAlgebra.mapDomain_add, map_add]
  | single e a =>
    rw [AddMonoidAlgebra.mapDomain_single, finiteLaurentEvaluation_single,
      finiteLaurentEvaluation_single]
    congr 1
    refine Eq.trans ?_ (Equiv.prod_comp π (fun j => ((z j ^ (e ∘ π.symm) j : ℂˣ) : ℂ)))
    simp

namespace IsFiniteLaurentOn

variable {S T : Set (Fin r → ℂˣ)} {f g : (Fin r → ℂˣ) → ℂ}

theorem mono (hf : IsFiniteLaurentOn T f) (h : S ⊆ T) : IsFiniteLaurentOn S f := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun z hz => hp z (h hz)⟩

theorem congr (hf : IsFiniteLaurentOn S f) (h : ∀ z ∈ S, f z = g z) : IsFiniteLaurentOn S g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun z hz => (h z hz).symm.trans (hp z hz)⟩

theorem const (a : ℂ) : IsFiniteLaurentOn S (fun _ => a) :=
  ⟨AddMonoidAlgebra.single 0 a, fun z _ => by simp⟩

/-- The value of a polynomial is a finite Laurent function. -/
theorem eval (p : AddMonoidAlgebra ℂ (Fin r → ℤ)) :
    IsFiniteLaurentOn S (fun z => finiteLaurentEvaluation z p) :=
  ⟨p, fun _ _ => rfl⟩

/-- A Laurent monomial. -/
theorem monomial (e : Fin r → ℤ) : IsFiniteLaurentOn S (fun z => ∏ i, ((z i ^ e i : ℂˣ) : ℂ)) :=
  ⟨AddMonoidAlgebra.single e 1, fun z _ => by rw [finiteLaurentEvaluation_single, one_mul]⟩

theorem add (hf : IsFiniteLaurentOn S f) (hg : IsFiniteLaurentOn S g) :
    IsFiniteLaurentOn S (fun z => f z + g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun z hz => by rw [map_add, ← hp z hz, ← hq z hz]⟩

theorem mul (hf : IsFiniteLaurentOn S f) (hg : IsFiniteLaurentOn S g) :
    IsFiniteLaurentOn S (fun z => f z * g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun z hz => by rw [map_mul, ← hp z hz, ← hq z hz]⟩

theorem sub (hf : IsFiniteLaurentOn S f) (hg : IsFiniteLaurentOn S g) :
    IsFiniteLaurentOn S (fun z => f z - g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun z hz => by rw [map_sub, ← hp z hz, ← hq z hz]⟩

theorem const_mul (a : ℂ) (hf : IsFiniteLaurentOn S f) :
    IsFiniteLaurentOn S (fun z => a * f z) :=
  (const a).mul hf

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin r → ℂˣ) → ℂ}
    (hF : ∀ i ∈ s, IsFiniteLaurentOn S (F i)) :
    IsFiniteLaurentOn S (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (S := S) (0 : ℂ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → (Fin r → ℂˣ) → ℂ}
    (hF : ∀ i ∈ s, IsFiniteLaurentOn S (F i)) :
    IsFiniteLaurentOn S (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (S := S) (1 : ℂ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- Precomposition with a permutation of the coordinates. -/
theorem comp_perm (π : Equiv.Perm (Fin r)) (hf : IsFiniteLaurentOn S f) :
    IsFiniteLaurentOn ((fun z => z ∘ π) ⁻¹' S) (fun z => f (z ∘ π)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨AddMonoidAlgebra.mapDomain (fun e => e ∘ π.symm) p, fun z hz => by
    rw [← finiteLaurentEvaluation_comp_perm, ← hp _ hz]⟩

/-- On a nonempty open set the polynomial is unique, so a finite Laurent function on such a set
has a canonical extension to the whole torus. -/
theorem eq_of_eqOn_open (hS : IsOpen S) (hne : S.Nonempty)
    {p q : AddMonoidAlgebra ℂ (Fin r → ℤ)} (hp : ∀ z ∈ S, f z = finiteLaurentEvaluation z p)
    (hq : ∀ z ∈ S, f z = finiteLaurentEvaluation z q) : p = q :=
  finiteLaurent_eq_of_eqOn_open hS hne fun z hz => (hp z hz).symm.trans (hq z hz)

end IsFiniteLaurentOn

end Langlands.KazhdanPatterson
