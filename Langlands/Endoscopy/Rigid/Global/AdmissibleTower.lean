import Langlands.Endoscopy.Rigid.Global.Enlargement
import Langlands.Endoscopy.Rigid.Global.FiniteFactorization
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.Algebraic.Cardinality

/-! # Exhaustive admissible towers for fixed lifts

The condition that decomposition images cover every finite quotient is
necessary and sufficient for an admissible tower using those embeddings.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GaloisCohomology IsDedekindDomain IntermediateField

universe u

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}

private theorem countable_places : Countable (Place F) := by
  let T (n : ℕ+) := {v : HeightOneSpectrum (𝓞 F) | ((n : ℕ) : 𝓞 F) ∈ v.asIdeal}
  have hc : (⋃ n, T n).Countable := Set.countable_iUnion
    (fun n => (finite_setOf_natCast_mem (K := F) n.ne_zero).countable)
  have : Countable (HeightOneSpectrum (𝓞 F)) := by
    apply Set.countable_univ_iff.mp (hc.mono _)
    intro v _
    exact Set.mem_iUnion.mpr ⟨⟨Ideal.absNorm v.asIdeal,
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)⟩, Ideal.absNorm_mem _⟩
  unfold Place
  infer_instance

private theorem primitive (i : Index F) :
    ∃ a : AlgebraicClosure F, IntermediateField.adjoin F {a} = i.field := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F i.field
  exact ⟨a.val, by rw [← lift_adjoin_simple F i.field a, ha, lift_top]⟩

/-- A primitive element, a positive order and finitely many places suffice
to specify an index. -/
theorem Index.countable : Countable (Index F) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (AlgebraicClosure F) := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : Countable (Place F) := countable_places
  choose a ha using (primitive (F := F))
  refine Function.Injective.countable (f := fun i : Index F => (a i, i.level.order, i.places)) ?_
  intro i j h
  obtain ⟨h₁, h'⟩ := Prod.mk.inj h
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h'
  have he : i.field = j.field := by rw [← ha i, ← ha j, h₁]
  have hs : i.level.subgroup = j.level.subgroup := by
    apply OpenNormalSubgroup.toSubgroup_injective
    exact (fixingSubgroup_fixedField_openNormalSubgroup i.level.subgroup).symm.trans
      ((congrArg IntermediateField.fixingSubgroup he).trans
        (fixingSubgroup_fixedField_openNormalSubgroup j.level.subgroup))
  have hl := Level.ext hs h₂
  cases i
  cases j
  exact congr (congrArg Index.mk hl) h₃

namespace CoversQuotients

variable (h : CoversQuotients ι)

include h in
theorem cofinal (i : Index F) : ∃ j, i ≤ j ∧ j.Admissible ι := by
  obtain ⟨S, hs, ha⟩ := Index.exists_admissible_enlargement (h i)
  exact ⟨i.withPlaces S, ⟨(Index.refl i).1, hs⟩, ha⟩

include h in
private theorem next (i j : Index F) : ∃ k, i ≤ k ∧ j ≤ k ∧ k.Admissible ι := by
  obtain ⟨l, hi, hj⟩ := Index.common i j
  obtain ⟨k, hk, ha⟩ := h.cofinal l
  exact ⟨k, Index.trans hi hk, Index.trans hj hk, ha⟩

include h in
theorem exists_tower : ∃ T : Tower F, T.Admissible ι := by
  have : Countable (Index F) := Index.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (Index F)
  choose step hstep using h.next
  let f : ℕ → Index F := Nat.rec (step (e 0) (e 0)) (fun n i => step i (e (n + 1)))
  have hs (n) : f n ≤ f (n + 1) := (hstep (f n) (e (n + 1))).1
  have hm {m n} (hmn : m ≤ n) : f m ≤ f n := by
    induction hmn with
    | refl => exact Index.refl _
    | step h₀ ih => exact Index.trans ih (hs _)
  have ha (n) : e n ≤ f n ∧ (f n).Admissible ι := by
    cases n with
    | zero => exact (hstep (e 0) (e 0)).2
    | succ n => exact (hstep (f n) (e (n + 1))).2
  have hc (i) : ∃ n, i ≤ f n := by
    obtain ⟨n, rfl⟩ := he i
    exact ⟨n, (ha n).1⟩
  exact ⟨⟨f, hm, hc⟩, fun n => (ha n).2⟩

/-- An exhaustive admissible tower with the prescribed system of lifts. -/
def tower (h : CoversQuotients ι) : Tower F := h.exists_tower.choose

theorem admissible_tower (h : CoversQuotients ι) : h.tower.Admissible ι :=
  h.exists_tower.choose_spec

end CoversQuotients

theorem coversQuotients_iff : CoversQuotients ι ↔ ∃ T : Tower F, T.Admissible ι :=
  ⟨CoversQuotients.exists_tower, fun ⟨_, h⟩ => h.coversQuotients⟩

end Langlands.Endoscopy.Rigid.Global
