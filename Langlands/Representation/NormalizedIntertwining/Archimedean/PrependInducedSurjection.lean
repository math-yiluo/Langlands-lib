import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementSurjections
import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations

/-! # Exactness after adjoining a first block -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Adjoin a first block of rank `d` to a shape of rank `N`. -/
def prependInducingShape {N M : ℕ} (d : ℕ) (hd : 0 < d) (B : BlockShape N) (hM : d + N = M) :
    BlockShape M where
  length := B.length + 1
  size := Fin.cons d B.size
  positive := Fin.cases hd B.positive
  sum_eq := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simpa only [Fin.cons_succ, B.sum_eq] using hM

variable {F : Type} [RCLike F] {N M d : ℕ}

/-- The first block and the coefficients of the induction on the remaining blocks. -/
def prependInducingBlocks {hd : 0 < d} {B : BlockShape N} {hM : d + N = M}
    (δ : Block F d) (π : Blocks F B) : Blocks F (prependInducingShape d hd B hM) :=
  Fin.cases
    (motive := fun i : Fin (B.length + 1) => Block F ((prependInducingShape d hd B hM).size i))
    δ π

/-- A surjection between normalized inductions stays surjective after
adjoining the same first block with the same complex exponent. -/
def PrependInducedSurjectionFor (F : Type) [RCLike F] : Prop :=
  ∀ (N M d : ℕ) (_hN : 0 < N) (hd : 0 < d) (hM : d + N = M)
    (B C : BlockShape N) (δ : Block F d) (z : ℂ)
    (π : Blocks F B) (π' : Blocks F C) (s : Fin B.length → ℂ) (s' : Fin C.length → ℂ),
    IsAdmissibleGKModule δ.gkRep →
    (∀ i, IsAdmissibleGKModule (π i).gkRep) →
    (∀ i, IsAdmissibleGKModule (π' i).gkRep) →
    (∃ Q : InducedMap π s π' s', Function.Surjective Q.1) →
    ∃ Q : InducedMap
        (B := prependInducingShape d hd B hM) (B' := prependInducingShape d hd C hM)
        (prependInducingBlocks δ π) (Fin.cons z s) (prependInducingBlocks δ π') (Fin.cons z s'),
      Function.Surjective Q.1

private abbrev prependOuterShape (hN : 0 < N) (hd : 0 < d) (hM : d + N = M) :=
  prependInducingShape d hd (repeatedShape 0 N hN (Nat.one_mul N)) hM

private def prependRefinement (hN : 0 < N) (hd : 0 < d) (hM : d + N = M)
    (B : BlockShape N) : BlockRefinement (prependOuterShape hN hd hM) :=
  Fin.cases (motive := fun i => BlockShape ((prependOuterShape hN hd hM).size i))
    (repeatedShape 0 d hd (Nat.one_mul d)) (fun _ => B)

private def prependInnerBlocks (hN : 0 < N) (hd : 0 < d) (hM : d + N = M)
    {B : BlockShape N} (δ : Block F d) (π : Blocks F B) :
    ∀ i, Blocks F (prependRefinement hN hd hM B i) :=
  Fin.cases (motive := fun i => Blocks F (prependRefinement hN hd hM B i)) (fun _ => δ) (fun _ => π)

private def prependInnerParameter (hN : 0 < N) (hd : 0 < d) (hM : d + N = M)
    {B : BlockShape N} (z : ℂ) (s : Fin B.length → ℂ) :
    ∀ i, Fin (prependRefinement hN hd hM B i).length → ℂ :=
  Fin.cases (motive := fun i => Fin (prependRefinement hN hd hM B i).length → ℂ)
    (fun _ => z) (fun _ => s)

private theorem prependRefinement_length (hN : 0 < N) (hd : 0 < d) (hM : d + N = M)
    (B : BlockShape N) :
    ((prependOuterShape hN hd hM).flatten (prependRefinement hN hd hM B)).length = B.length + 1 := by
  change (∑ i : Fin 2, (prependRefinement hN hd hM B i).length) = B.length + 1
  rw [Fin.sum_univ_two]
  exact Nat.add_comm _ _

private theorem prependFlattenedData (hN : 0 < N) (hd : 0 < d) (hM : d + N = M)
    {B : BlockShape N} (δ : Block F d) (z : ℂ) (π : Blocks F B) (s : Fin B.length → ℂ) :
    let C := prependOuterShape hN hd hM
    let R := prependRefinement hN hd hM B
    C.flatten R = prependInducingShape d hd B hM ∧
      HEq (flattenedBlocks (B := C) (S := R) (prependInnerBlocks hN hd hM δ π))
        (prependInducingBlocks (hd := hd) (hM := hM) δ π) ∧
      HEq (complexRefinedParameter C R (prependInnerParameter hN hd hM (B := B) z s) 0)
        (Fin.cons z s : Fin (B.length + 1) → ℂ) := by
  intro C R
  let e := C.flattenBlockEquiv R
  let e' := e.trans (finCongr (prependRefinement_length hN hd hM B))
  let πf := prependInducingBlocks (hd := hd) (hM := hM) δ π
  let sf : Fin (B.length + 1) → ℂ := Fin.cons z s
  let Γ := prependInnerBlocks hN hd hM δ π
  let v := prependInnerParameter hN hd hM (B := B) z s
  have he₀ (j : Fin 1) : e' ⟨(0 : Fin 2), j⟩ = 0 := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    apply Fin.ext
    change (finSigmaFinEquiv (n := fun i : Fin 2 => (R i).length)
      ⟨0, (0 : Fin 1)⟩).val = 0
    simp
  have he₁ (j : Fin B.length) : e' ⟨(1 : Fin 2), j⟩ = j.succ := by
    apply Fin.ext
    change (finSigmaFinEquiv (n := fun i : Fin 2 => (R i).length) ⟨1, j⟩).val = j.val + 1
    exact Nat.add_comm _ _
  have hdata (q : Σ i : Fin 2, Fin (R i).length) :
      (R q.1).size q.2 = (prependInducingShape d hd B hM).size (e' q) ∧
        HEq (Γ q.1 q.2) (πf (e' q)) ∧ v q.1 q.2 = sf (e' q) := by
    obtain ⟨i, j⟩ := q
    fin_cases i
    · erw [he₀ j]
      exact ⟨rfl, HEq.rfl, rfl⟩
    · erw [he₁ j]
      exact ⟨rfl, HEq.rfl, rfl⟩
  have h := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := C) (S := R) Γ) (π' := πf)
    (s := complexRefinedParameter C R v 0) (s' := sf)
    e e' (fun _ => rfl) ?_ ?_ ?_
  · exact ⟨eq_of_heq h.2.1, h.2.2⟩
  · intro q
    rw [C.flatten_size_flattenBlockEquiv]
    exact (hdata q).1
  · intro q
    change HEq (Γ (e.symm (e q)).1 (e.symm (e q)).2) (πf (e' q))
    rw [Equiv.symm_apply_apply]
    exact (hdata q).2.1
  · intro q
    change 0 + v (e.symm (e q)).1 (e.symm (e q)).2 = sf (e' q)
    rw [Equiv.symm_apply_apply, zero_add]
    exact (hdata q).2.2

/-- Identifying both inducing data transports the existence of a surjective
intertwiner. -/
theorem inducedSurjection_congr {N : ℕ} {B B' C C' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {τ : Blocks F C} {τ' : Blocks F C'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} {t : Fin C.length → ℂ} {t' : Fin C'.length → ℂ}
    (hB : B = B') (hπ : HEq π π') (hs : HEq s s')
    (hC : C = C') (hτ : HEq τ τ') (ht : HEq t t')
    (h : ∃ Q : InducedMap π s τ t, Function.Surjective Q.1) :
    ∃ Q : InducedMap π' s' τ' t', Function.Surjective Q.1 := by
  subst B'
  subst C'
  cases hπ
  cases hτ
  cases hs
  cases ht
  exact h

set_option maxHeartbeats 2200000 in
private theorem prependInducedSurjectionFor
    (hR : RefinementSurjectionsFor F) : PrependInducedSurjectionFor F := by
  intro N M d hN hd hM B C δ z π π' s s' hδ hπ hπ' hQ
  let A := prependOuterShape hN hd hM
  let R := prependRefinement hN hd hM B
  let R' := prependRefinement hN hd hM C
  let Γ := prependInnerBlocks hN hd hM δ π
  let Γ' := prependInnerBlocks hN hd hM δ π'
  let v := prependInnerParameter hN hd hM (B := B) z s
  let v' := prependInnerParameter hN hd hM (B := C) z s'
  have hΓ (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Γ i) j).gkRep := by
    fin_cases i
    · exact fun _ => hδ
    · exact hπ
  have hΓ' (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Γ' i) j).gkRep := by
    fin_cases i
    · exact fun _ => hδ
    · exact hπ'
  have hinner (i : Fin 2) : ∃ Q : InducedMap (Γ i) (v i) (Γ' i) (v' i), Function.Surjective Q.1 := by
    fin_cases i
    · exact ⟨HarishChandraPair.coefficientIntertwinersId _ _, Function.surjective_id⟩
    · exact hQ
  obtain ⟨hB, hδB, hsB⟩ := prependFlattenedData hN hd hM δ z π s
  obtain ⟨hC, hδC, hsC⟩ := prependFlattenedData hN hd hM δ z π' s'
  have hLift := hR M A R R' Γ Γ' v v' 0 hΓ hΓ' hinner
  exact inducedSurjection_congr (F := F)
    (π := flattenedBlocks (B := A) (S := R) Γ) (π' := prependInducingBlocks δ π)
    (τ := flattenedBlocks (B := A) (S := R') Γ') (τ' := prependInducingBlocks δ π')
    (s := complexRefinedParameter A R v 0) (s' := Fin.cons z s)
    (t := complexRefinedParameter A R' v' 0) (t' := Fin.cons z s')
    hB hδB hsB hC hδC hsC hLift

/-- Adjoining a first block preserves surjectivity over the real and complex fields. -/
def PrependInducedSurjectionStatement : Prop :=
  PrependInducedSurjectionFor ℝ ∧ PrependInducedSurjectionFor ℂ

theorem prependInducedSurjection : PrependInducedSurjectionStatement :=
  ⟨prependInducedSurjectionFor refinementSurjections.1.2,
    prependInducedSurjectionFor refinementSurjections.2.2⟩

end Langlands.NormalizedIntertwining.Archimedean
