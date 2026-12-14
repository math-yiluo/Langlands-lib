import Langlands.Covering.KazhdanPatterson.KPPowerCentralizer
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

/-! # Iterated centralizers for a semisimple power -/

noncomputable section
namespace Langlands.KazhdanPatterson

open _root_.Algebra Module Finset HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The subalgebra cut out in `S` by commutation with `e`, viewed inside `A`. -/
def kpCentralizerStep (S : Subalgebra F A) (e : S) : Subalgebra F A :=
  S ⊓ Subalgebra.centralizer F ({(e : A)} : Set A)

/-- Identify the intrinsic centralizer with its image under the inclusion. -/
def kpCentralizerStepEquiv (S : Subalgebra F A) (e : S) :
    Subalgebra.centralizer F ({e} : Set S) ≃ₐ[F] kpCentralizerStep S e where
  toFun x := ⟨x.val.val, x.val.property, (mem_centralizer_singleton_iff F).mpr
    (congrArg Subtype.val ((mem_centralizer_singleton_iff F).mp x.property))⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, (mem_centralizer_singleton_iff F).mpr
    (Subtype.ext ((mem_centralizer_singleton_iff F).mp x.property.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- A property stable under centralizing a single idempotent descends to the
joint centralizer of any finite family of commuting idempotents in `S`. -/
theorem kpJointCentralizer_induction {ι : Type*} [Fintype ι] (S : Subalgebra F A)
    (e : ι → A) (he : ∀ i, e i ∈ S) (hi : ∀ i, IsIdempotentElem (e i))
    (hc : ∀ i j, Commute (e i) (e j)) (P : Subalgebra F A → Prop)
    (base : P S) (step : ∀ (T : Subalgebra F A) (a : T), IsIdempotentElem a → P T →
      P (kpCentralizerStep T a)) : P (S ⊓ Subalgebra.centralizer F (Set.range e)) := by
  classical
  let C (s : Finset ι) := S ⊓ Subalgebra.centralizer F (e '' (s : Set ι))
  have mem (s : Finset ι) (x : A) : x ∈ C s ↔ x ∈ S ∧ ∀ i ∈ s, e i * x = x * e i := by
    simp [C, Subalgebra.mem_centralizer_iff]
  suffices ∀ s, P (C s) by simpa [C] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : C ∅ = S := by ext x; simp [mem]
    exact h.symm ▸ base
  | @insert i s _ ih =>
    let a : C s := ⟨e i, (mem s _).mpr ⟨he i, fun j _ => (hc j i).eq⟩⟩
    have ha : IsIdempotentElem a := Subtype.ext (hi i)
    have h : C (insert i s) = kpCentralizerStep (C s) a := by
      ext x
      change x ∈ C (insert i s) ↔ x ∈ C s ∧ x ∈ Subalgebra.centralizer F ({e i} : Set A)
      simp only [mem, forall_mem_insert, mem_centralizer_singleton_iff]
      tauto
    rw [h]
    exact step _ a ha ih

variable {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  {n r : ℕ} {c : ℤ} {ζ : F}

/-- Iterate a single-idempotent descent from the power centralizer to the root centralizer. -/
theorem kpPowerCentralizer_induction (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (x : (End F M)ˣ)
    (hs : ((x : End F M) ^ n).IsSemisimple) (P : Subalgebra F (End F M) → Prop)
    (base : P (Subalgebra.centralizer F ({(x : End F M) ^ n} : Set (End F M))))
    (step : ∀ (T : Subalgebra F (End F M)) (a : T), IsIdempotentElem a → P T →
      P (kpCentralizerStep T a)) : P (Subalgebra.centralizer F ({(x : End F M)} : Set (End F M))) := by
  obtain ⟨e, _, hi, ho, hc, hiff⟩ := kpPowerCentralizer h hr hζ hn x hs
  let S := Subalgebra.centralizer F ({(x : End F M) ^ n} : Set (End F M))
  have he (i) : e i ∈ S := (mem_centralizer_singleton_iff F).mpr ((hc i).pow_left n).eq
  have hcomm (i j) : Commute (e i) (e j) := by
    by_cases hij : i = j
    · subst j; exact Commute.refl _
    exact (ho i j hij).trans (ho j i (Ne.symm hij)).symm
  have eq : Subalgebra.centralizer F ({(x : End F M)} : Set (End F M)) =
      S ⊓ Subalgebra.centralizer F (Set.range e) := by
    ext b
    change b ∈ Subalgebra.centralizer F ({(x : End F M)} : Set (End F M)) ↔
      b ∈ S ∧ b ∈ Subalgebra.centralizer F (Set.range e)
    rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
      Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    simpa only [Commute, SemiconjBy, eq_comm] using hiff b
  rw [eq]
  exact kpJointCentralizer_induction S e he hi hcomm P base step

end Langlands.KazhdanPatterson
