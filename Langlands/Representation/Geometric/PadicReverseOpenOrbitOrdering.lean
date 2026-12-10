import Langlands.Group.GL.BlockIwahoriBasis
import Langlands.Group.GL.OppositeBlockIntersection
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Representation.Geometric.GeometricLemmaProof
import Langlands.Representation.Geometric.LeadingOppositeFiltration
import Langlands.Representation.Whittaker.TwoBlockCellSectionProof
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The inverse-reversal orbit first in the p-adic support ordering -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Geometric

open GeneralLinear PadicField.TopologicalData QuotientIntegration

universe uG uF

namespace OrderedDoubleCosets

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {P Q : Subgroup G} {m : ℕ}

/-- Moving an open orbit to the front preserves openness of the initial unions. -/
theorem exists_moveOpenFirst (t : OrderedDoubleCosets P Q (m + 1)) (a : Fin (m + 1))
    (ha : IsOpen (cosetOrbit P Q (t.representative a))) :
    ∃ (e : Fin (m + 1) ≃ Fin (m + 1)) (t' : OrderedDoubleCosets P Q (m + 1)),
      e 0 = a ∧ ∀ i, t'.representative i = t.representative (e i) := by
  let e := (finSuccEquiv m).trans (finSuccEquiv' a).symm
  have he₀ : e 0 = a := by simp [e]
  have he (i : Fin m) : e i.succ = a.succAbove i := by simp [e]
  refine ⟨e, ⟨t.representative ∘ e, ?_, ?_, ?_⟩, he₀, fun _ => rfl⟩
  · intro x
    obtain ⟨i, hi⟩ := t.covers x
    exact ⟨e.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩
  · intro i j hij
    exact t.disjoint (fun h => hij (e.injective h))
  · intro k
    by_cases hk : k.val = 0
    · have hEmpty : {x | ∃ i : Fin (m + 1), i.val < k.val ∧
          x ∈ cosetOrbit P Q (t.representative (e i))} = ∅ := by
        ext x
        simp [hk]
      simpa only [Function.comp_apply, hEmpty] using isOpen_empty
    · let b : Fin (m + 2) := ⟨if k.val ≤ a.val + 1 then k.val - 1 else k.val, by
        split <;> omega⟩
      have hprefix (i : Fin m) : i.succ.val < k.val ↔ (a.succAbove i).val < b.val := by
        change i.val + 1 < k.val ↔ (a.succAbove i).val < b.val
        by_cases hi : i.castSucc < a
        · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
          simp only [Fin.val_castSucc]
          change i.val < a.val at hi
          dsimp [b]
          split <;> omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi)]
          simp only [Fin.val_succ]
          have hi' : a.val ≤ i.val := le_of_not_gt hi
          dsimp [b]
          split <;> omega
      have hbelow (i : Fin (m + 1)) : (e i).val < b.val → i.val < k.val := by
        refine Fin.cases (fun _ => Nat.pos_of_ne_zero hk) (fun j hj => ?_) i
        rw [he] at hj
        exact (hprefix j).mpr hj
      have hu : {x | ∃ i : Fin (m + 1), i.val < k.val ∧
          x ∈ cosetOrbit P Q (t.representative (e i))} =
          cosetOrbit P Q (t.representative a) ∪ t.initialOrbits b := by
        ext x
        constructor
        · rintro ⟨i, hi, hx⟩
          induction i using Fin.cases with
          | zero =>
              rw [he₀] at hx
              exact Or.inl hx
          | succ i =>
              rw [he] at hx
              exact Or.inr ⟨a.succAbove i, (hprefix i).mp hi, hx⟩
        · rintro (hx | ⟨j, hj, hx⟩)
          · exact ⟨0, Nat.pos_of_ne_zero hk, by simpa only [he₀] using hx⟩
          · obtain ⟨i, rfl⟩ := e.surjective j
            exact ⟨i, hbelow i hj, hx⟩
      change IsOpen {x | ∃ i : Fin (m + 1), i.val < k.val ∧
        x ∈ cosetOrbit P Q (t.representative (e i))}
      rw [hu]
      exact ha.union (t.initial_open b)

/-- The first initial union is the orbit of the first representative. -/
theorem initialOrbits_one (t : OrderedDoubleCosets P Q (m + 1)) :
    t.initialOrbits 1 = cosetOrbit P Q (t.representative 0) := by
  ext x
  constructor
  · rintro ⟨i, hi, hx⟩
    have he : i = 0 := Fin.ext (by
      change i.val < 1 at hi
      change i.val = 0
      omega)
    simpa only [he] using hx
  · intro hx
    exact ⟨0, Nat.zero_lt_one, hx⟩

end OrderedDoubleCosets

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The inverse reversal represents the open orbit for a parabolic and the
standard parabolic of the reversed block shape. -/
theorem isOpen_cosetOrbit_inverseReversal (T : F.TopologicalData) {n : ℕ}
    (B : BlockShape n) :
    letI := T.topology
    IsOpen (cosetOrbit (B.parabolic F.Carrier) (B.reverse.parabolic F.Carrier)
      (permutation n F.Carrier (inverseReversalMinimal B).val)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let P := B.parabolic F.Carrier
  let Q := B.oppositeParabolic F.Carrier
  let C := B.reverse.parabolic F.Carrier
  let w := B.reverseMatrix F.Carrier
  have hw : permutation n F.Carrier (inverseReversalMinimal B).val = w⁻¹ :=
    map_inv (permutation n F.Carrier) _
  obtain ⟨K, -, -, hK⟩ := B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization
    T (U := Set.univ) Filter.univ_mem
  have hK' (k : GeneralLinear n F.Carrier) (hk : k ∈ K) :
      ∃ x ∈ P, ∃ y ∈ Q, k = x * y := by
    obtain ⟨⟨l, m, u⟩, h⟩ :=
      (BlockShape.HasBlockIwahoriFactorization.bijective B T hK).2 ⟨k⁻¹, K.inv_mem hk⟩
    have hmul : l.val * m.val * u.val = k⁻¹ := congrArg Subtype.val h
    have hl := (B.mem_iwahoriLower F.Carrier K.toSubgroup l.val).mp l.property
    have hm := (B.mem_iwahoriLevi F.Carrier K.toSubgroup m.val).mp m.property
    have hu := (B.mem_iwahoriUpper F.Carrier K.toSubgroup u.val).mp u.property
    refine ⟨u.val⁻¹ * m.val⁻¹, P.mul_mem (P.inv_mem (B.unipotentSubgroup_le_parabolic _ hu.2))
      (P.inv_mem (B.leviSubgroup_le_parabolic _ hm.2)), l.val⁻¹,
      Q.inv_mem (B.oppositeUnipotentSubgroup_le_oppositeParabolic _ hl.2), ?_⟩
    rw [← inv_inv k, ← hmul, mul_inv_rev, mul_inv_rev, mul_assoc]
  have ho : IsOpen (cosetOrbit P Q 1) :=
    Whittaker.isOpen_cosetOrbit_one P Q (Whittaker.isOpen_mul_of_openSubgroup P Q K hK')
  rw [hw]
  have ho' : cosetOrbit P C w⁻¹ = (rightTranslate P w) '' cosetOrbit P Q 1 := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      let q : Q := ⟨w * (c : GeneralLinear n F.Carrier) * w⁻¹,
        (B.reverseMatrix_conj_mem_oppositeParabolic_iff F.Carrier _).mpr c.property⟩
      refine ⟨Induction.quotientMap P (q : GeneralLinear n F.Carrier), ⟨q, by simp⟩, ?_⟩
      change Induction.quotientMap P ((w * (c : GeneralLinear n F.Carrier) * w⁻¹) * w) =
        Induction.quotientMap P (w⁻¹⁻¹ * (c : GeneralLinear n F.Carrier))
      simp [mul_assoc]
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      let c : C := ⟨w⁻¹ * (q : GeneralLinear n F.Carrier) * w,
        (B.reverseMatrix_conj_mem_oppositeParabolic_iff F.Carrier _).mp (by
          change w * (w⁻¹ * (q : GeneralLinear n F.Carrier) * w) * w⁻¹ ∈ Q
          simp [mul_assoc])⟩
      refine ⟨c, ?_⟩
      change Induction.quotientMap P (w⁻¹⁻¹ * (w⁻¹ * (q : GeneralLinear n F.Carrier) * w)) =
        Induction.quotientMap P ((1⁻¹ * (q : GeneralLinear n F.Carrier)) * w)
      simp [mul_assoc]
  rw [ho']
  exact (rightTranslate P w).isOpenMap _ ho

/-- A standard parabolic and its reversed shape admit a support ordering
by minimal representatives with inverse reversal first. -/
def PadicReverseOpenOrbitOrderingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    (n : ℕ), 0 < n → ∀ B : BlockShape n,
    letI := T.topology
    ∃ (m : ℕ) (e : Fin (m + 1) ≃ MinimalRepresentatives B B.reverse)
      (t : OrderedDoubleCosets (B.parabolic F.Carrier) (B.reverse.parabolic F.Carrier) (m + 1)),
      (∀ i, t.representative i = permutation n F.Carrier (e i).val) ∧
      e 0 = inverseReversalMinimal B ∧
      t.initialOrbits 1 = cosetOrbit (B.parabolic F.Carrier) (B.reverse.parabolic F.Carrier)
        (permutation n F.Carrier (inverseReversalMinimal B).val)

theorem padicReverseOpenOrbitOrdering : PadicReverseOpenOrbitOrderingStatement.{uF} := by
  intro p hp F T n hn B
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearNonarchimedean n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearT2Space n
  let := T.generalLinearSigmaCompactSpace n
  have hBruhat := padicParabolicBruhat.{uF} p F n hn B B.reverse
  have hfinite : Finite (DoubleCoset.Quotient
      (B.parabolic F.Carrier : Set (GeneralLinear n F.Carrier))
      (B.reverse.parabolic F.Carrier : Set (GeneralLinear n F.Carrier))) :=
    Finite.of_surjective _ hBruhat.surjective
  obtain ⟨l, ⟨s⟩⟩ :=
    (closedSubgroupOrbitOrdering_of_finiteOrbitOrdering
      Langlands.Topology.finiteOrbitOrdering) (GeneralLinear n F.Carrier)
        (B.parabolic F.Carrier) (B.reverse.parabolic F.Carrier)
        (B.isClosed_parabolic F.Carrier) (B.reverse.isClosed_parabolic F.Carrier) hfinite
  have hl : l ≠ 0 := by
    intro hl
    subst l
    exact Fin.elim0 ((s.covers (Induction.quotientMap _ 1)).choose)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  let o := minimalPermutationOrdering B B.reverse s hBruhat
  let a := o.1.symm (inverseReversalMinimal B)
  have ha : IsOpen (cosetOrbit (B.parabolic F.Carrier) (B.reverse.parabolic F.Carrier)
      (o.2.val.representative a)) := by
    rw [o.2.property, show o.1 a = inverseReversalMinimal B from o.1.apply_symm_apply _]
    exact isOpen_cosetOrbit_inverseReversal T B
  obtain ⟨r, t, hr, ht⟩ := o.2.val.exists_moveOpenFirst a ha
  have hrep (i : Fin (m + 1)) : t.representative i = permutation n F.Carrier (o.1 (r i)).val :=
    (ht i).trans (o.2.property _)
  have hfirst : o.1 (r 0) = inverseReversalMinimal B := hr ▸ o.1.apply_symm_apply _
  refine ⟨m, r.trans o.1, t, hrep, hfirst, ?_⟩
  rw [t.initialOrbits_one, hrep, hfirst]

end Langlands.Geometric
