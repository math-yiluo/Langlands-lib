import Langlands.Representation.NormalizedIntertwining.Archimedean.PrependInducedSurjection

/-! # Exactness after adjoining a last block -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Adjoin a last block of rank `d` to a shape of rank `N`. -/
def appendInducingShape {N M : ℕ} (d : ℕ) (hd : 0 < d) (B : BlockShape N) (hM : N + d = M) :
    BlockShape M where
  length := B.length + 1
  size := Fin.snoc B.size d
  positive := fun i => Fin.lastCases
    (by simpa only [Fin.snoc_last] using hd)
    (fun j => by simpa only [Fin.snoc_castSucc] using B.positive j) i
  sum_eq := by
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simpa only [Fin.snoc_castSucc, B.sum_eq] using hM

variable {F : Type} [RCLike F] {N M d : ℕ}

/-- The coefficients of the induction followed by a fixed last block. -/
def appendInducingBlocks {hd : 0 < d} {B : BlockShape N} {hM : N + d = M}
    (π : Blocks F B) (δ : Block F d) : Blocks F (appendInducingShape d hd B hM) :=
  Fin.snoc (α := fun i => Block F ((appendInducingShape d hd B hM).size i))
    (fun j => cast (congrArg (Block F) (Fin.snoc_castSucc (α := fun _ => ℕ) d B.size j).symm) (π j))
    (cast (congrArg (Block F) (Fin.snoc_last (α := fun _ => ℕ) d B.size).symm) δ)

/-- A surjection between normalized inductions stays surjective after
adjoining the same last block with the same complex exponent. -/
def AppendInducedSurjectionFor (F : Type) [RCLike F] : Prop :=
  ∀ (N M d : ℕ) (_hN : 0 < N) (hd : 0 < d) (hM : N + d = M)
    (B C : BlockShape N) (δ : Block F d) (z : ℂ)
    (π : Blocks F B) (π' : Blocks F C) (s : Fin B.length → ℂ) (s' : Fin C.length → ℂ),
    IsAdmissibleGKModule δ.gkRep →
    (∀ i, IsAdmissibleGKModule (π i).gkRep) →
    (∀ i, IsAdmissibleGKModule (π' i).gkRep) →
    (∃ Q : InducedMap π s π' s', Function.Surjective Q.1) →
    ∃ Q : InducedMap
        (B := appendInducingShape d hd B hM) (B' := appendInducingShape d hd C hM)
        (appendInducingBlocks π δ) (Fin.snoc s z) (appendInducingBlocks π' δ) (Fin.snoc s' z),
      Function.Surjective Q.1

private abbrev appendOuterShape (hN : 0 < N) (hd : 0 < d) (hM : N + d = M) :=
  prependInducingShape N hN (repeatedShape 0 d hd (Nat.one_mul d)) hM

private def appendRefinement (hN : 0 < N) (hd : 0 < d) (hM : N + d = M)
    (B : BlockShape N) : BlockRefinement (appendOuterShape hN hd hM) :=
  Fin.cases (motive := fun i => BlockShape ((appendOuterShape hN hd hM).size i))
    B (fun _ => repeatedShape 0 d hd (Nat.one_mul d))

private def appendInnerBlocks (hN : 0 < N) (hd : 0 < d) (hM : N + d = M)
    {B : BlockShape N} (π : Blocks F B) (δ : Block F d) :
    ∀ i, Blocks F (appendRefinement hN hd hM B i) :=
  Fin.cases (motive := fun i => Blocks F (appendRefinement hN hd hM B i))
    π (fun _ _ => δ)

private def appendInnerParameter (hN : 0 < N) (hd : 0 < d) (hM : N + d = M)
    {B : BlockShape N} (s : Fin B.length → ℂ) (z : ℂ) :
    ∀ i, Fin (appendRefinement hN hd hM B i).length → ℂ :=
  Fin.cases (motive := fun i => Fin (appendRefinement hN hd hM B i).length → ℂ)
    s (fun _ _ => z)

private theorem appendRefinement_length (hN : 0 < N) (hd : 0 < d) (hM : N + d = M)
    (B : BlockShape N) :
    ((appendOuterShape hN hd hM).flatten (appendRefinement hN hd hM B)).length = B.length + 1 := by
  change (∑ i : Fin 2, (appendRefinement hN hd hM B i).length) = B.length + 1
  rw [Fin.sum_univ_two]
  rfl

private theorem appendFlattenedData (hN : 0 < N) (hd : 0 < d) (hM : N + d = M)
    {B : BlockShape N} (δ : Block F d) (z : ℂ) (π : Blocks F B) (s : Fin B.length → ℂ) :
    let C := appendOuterShape hN hd hM
    let R := appendRefinement hN hd hM B
    C.flatten R = appendInducingShape d hd B hM ∧
      HEq (flattenedBlocks (B := C) (S := R) (appendInnerBlocks hN hd hM π δ))
        (appendInducingBlocks (hd := hd) (hM := hM) π δ) ∧
      HEq (complexRefinedParameter C R (appendInnerParameter hN hd hM (B := B) s z) 0)
        (Fin.snoc s z : Fin (B.length + 1) → ℂ) := by
  intro C R
  let e := C.flattenBlockEquiv R
  let e' := e.trans (finCongr (appendRefinement_length hN hd hM B))
  let πf := appendInducingBlocks (hd := hd) (hM := hM) π δ
  let sf : Fin (B.length + 1) → ℂ := Fin.snoc s z
  let Γ := appendInnerBlocks hN hd hM π δ
  let v := appendInnerParameter hN hd hM (B := B) s z
  have he₀ (j : Fin B.length) : e' ⟨(0 : Fin 2), j⟩ = j.castSucc := by
    apply Fin.ext
    change (finSigmaFinEquiv (n := fun i : Fin 2 => (R i).length) ⟨0, j⟩).val = j.val
    simp
  have he₁ (j : Fin 1) : e' ⟨(1 : Fin 2), j⟩ = Fin.last B.length := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    apply Fin.ext
    change (finSigmaFinEquiv (n := fun i : Fin 2 => (R i).length) ⟨1, (0 : Fin 1)⟩).val = B.length
    simp [R, appendRefinement]
  have hdata (q : Σ i : Fin 2, Fin (R i).length) :
      (R q.1).size q.2 = (appendInducingShape d hd B hM).size (e' q) ∧
        HEq (Γ q.1 q.2) (πf (e' q)) ∧ v q.1 q.2 = sf (e' q) := by
    obtain ⟨i, j⟩ := q
    fin_cases i
    · erw [he₀ j]
      change B.size j = Fin.snoc (α := fun _ => ℕ) B.size d j.castSucc ∧
        HEq (π j) (appendInducingBlocks (hd := hd) (hM := hM) π δ j.castSucc) ∧
        s j = Fin.snoc (α := fun _ => ℂ) s z j.castSucc
      refine ⟨(Fin.snoc_castSucc (α := fun _ => ℕ) d B.size j).symm, ?_,
        (Fin.snoc_castSucc (α := fun _ => ℂ) z s j).symm⟩
      rw [appendInducingBlocks, Fin.snoc_castSucc]
      exact (cast_heq _ _).symm
    · erw [he₁ j]
      change d = Fin.snoc (α := fun _ => ℕ) B.size d (Fin.last B.length) ∧
        HEq δ (appendInducingBlocks (hd := hd) (hM := hM) π δ (Fin.last B.length)) ∧
        z = Fin.snoc (α := fun _ => ℂ) s z (Fin.last B.length)
      refine ⟨(Fin.snoc_last (α := fun _ => ℕ) d B.size).symm, ?_,
        (Fin.snoc_last (α := fun _ => ℂ) z s).symm⟩
      rw [appendInducingBlocks, Fin.snoc_last]
      exact (cast_heq _ _).symm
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

set_option maxHeartbeats 2200000 in
private theorem appendInducedSurjectionFor
    (hR : RefinementSurjectionsFor F) : AppendInducedSurjectionFor F := by
  intro N M d hN hd hM B C δ z π π' s s' hδ hπ hπ' hQ
  let A := appendOuterShape hN hd hM
  let R := appendRefinement hN hd hM B
  let R' := appendRefinement hN hd hM C
  let Γ := appendInnerBlocks hN hd hM π δ
  let Γ' := appendInnerBlocks hN hd hM π' δ
  let v := appendInnerParameter hN hd hM (B := B) s z
  let v' := appendInnerParameter hN hd hM (B := C) s' z
  have hΓ (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Γ i) j).gkRep := by
    fin_cases i
    · exact hπ
    · exact fun _ => hδ
  have hΓ' (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Γ' i) j).gkRep := by
    fin_cases i
    · exact hπ'
    · exact fun _ => hδ
  have hinner (i : Fin 2) : ∃ Q : InducedMap (Γ i) (v i) (Γ' i) (v' i), Function.Surjective Q.1 := by
    fin_cases i
    · exact hQ
    · exact ⟨HarishChandraPair.coefficientIntertwinersId _ _, Function.surjective_id⟩
  obtain ⟨hB, hδB, hsB⟩ := appendFlattenedData hN hd hM δ z π s
  obtain ⟨hC, hδC, hsC⟩ := appendFlattenedData hN hd hM δ z π' s'
  have hLift := hR M A R R' Γ Γ' v v' 0 hΓ hΓ' hinner
  exact inducedSurjection_congr (F := F)
    (π := flattenedBlocks (B := A) (S := R) Γ) (π' := appendInducingBlocks π δ)
    (τ := flattenedBlocks (B := A) (S := R') Γ') (τ' := appendInducingBlocks π' δ)
    (s := complexRefinedParameter A R v 0) (s' := Fin.snoc s z)
    (t := complexRefinedParameter A R' v' 0) (t' := Fin.snoc s' z)
    hB hδB hsB hC hδC hsC hLift

/-- Adjoining a last block preserves surjectivity over the real and complex fields. -/
def AppendInducedSurjectionStatement : Prop :=
  AppendInducedSurjectionFor ℝ ∧ AppendInducedSurjectionFor ℂ

theorem appendInducedSurjection : AppendInducedSurjectionStatement :=
  ⟨appendInducedSurjectionFor refinementSurjections.1.2,
    appendInducedSurjectionFor refinementSurjections.2.2⟩
