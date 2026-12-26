import Langlands.Stabilization.Global.OrbitProducts

/-! # The weight and sign of a leading orbit entry -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global

universe u i r k z x d e s h m j v w t o p

namespace PositiveCharacters.LocalRows
variable {I : Type k} (R : LocalRows.{k,d,e} I)

private theorem norm_leading (i : I) : R.orbitNorm (R.leading i) = R.norm (R.lead i) :=
  (R.support _ (R.occurs i).2.2).1.trans (congrArg R.norm (R.occurs i).2.1)

private theorem leading_trivial (i : I) : R.trivial (R.leading i) :=
  (R.identity _ (R.occurs i).2.2 (by rw [(R.occurs i).2.1, R.dimension])).1

private theorem term_order : R.Triangular := by
  intro l b _ hb
  obtain ⟨hn, hp⟩ := mul_ne_zero_iff.mp (show (R.n l (R.standard b) : ℂ) * R.pairing b ≠ 0 from hb)
  have hn' : R.n l (R.standard b) ≠ 0 := fun h => hn (by rw [h, Int.cast_zero])
  obtain ⟨hN, hD⟩ := R.support b hp
  rw [R.norm_leading, hN]
  by_cases h : R.standard b = R.lead l
  · rw [h] at hD ⊢
    refine ⟨le_rfl, fun _ => ⟨(R.dimension l).le.trans hD, fun he => ?_⟩⟩
    have he' : R.orbitDim (R.orbit b) = R.dim (R.standard b) := by
      rw [← he, h]
      exact R.dimension l
    simpa only [coeff, h, R.unit, Int.cast_one, one_mul] using (R.identity b hp he').2
  · have hlt := R.lower l _ hn' h
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

private def summand (i l : I) (b : R.Triple) : ℂ :=
  if R.orbit b = R.leading i then R.coeff l b * R.gamma b else 0

private theorem summand_order (i l : I) (b : R.Triple) (hb : b ∈ R.terms l)
    (hne : R.summand i l b ≠ 0) :
    R.weight i ≤ R.weight l ∧ (R.weight i = R.weight l → 0 < R.summand i l b) := by
  unfold summand at hne ⊢
  split at hne
  next ho =>
    have h := R.term_order l b hb (mul_ne_zero_iff.mp hne).1
    rw [ho] at h
    refine ⟨Prod.Lex.toLex_le_toLex'.mpr ⟨h.1, fun he => (h.2 he).1⟩, fun he => ?_⟩
    simp only [weight, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at he
    rw [ite_eq_left ho]
    exact mul_pos ((h.2 he.1).2 he.2.symm) (Complex.zero_lt_real.mpr (R.positive b))
  next => exact (hne rfl).elim

private theorem entry_pos (i l : I) (he : R.weight i = R.weight l)
    (hex : ∃ b ∈ R.terms l, R.summand i l b ≠ 0) : 0 < R.entry (R.leading i) l := by
  change 0 < ∑ b ∈ R.terms l, R.summand i l b
  apply Finset.sum_pos'
  · intro b hb
    by_cases h : R.summand i l b = 0
    · exact h.ge
    exact ((R.summand_order i l b hb h).2 he).le
  · obtain ⟨b, hb, h⟩ := hex
    exact ⟨b, hb, (R.summand_order i l b hb h).2 he⟩

private theorem diagonal (i : I) : 0 < R.entry (R.leading i) i := by
  obtain ⟨hb, hstd, hp⟩ := R.occurs i
  refine R.entry_pos i i rfl ⟨_, hb, ?_⟩
  simp only [summand, leading, ite_true, coeff, hstd, R.unit, Int.cast_one, one_mul]
  exact mul_ne_zero hp (Complex.zero_lt_real.mpr (R.positive _)).ne'

private theorem entry_order (i l : I) (hne : R.entry (R.leading i) l ≠ 0) :
    R.weight i ≤ R.weight l ∧ (R.weight i = R.weight l → 0 < R.entry (R.leading i) l) := by
  change ∑ b ∈ R.terms l, R.summand i l b ≠ 0 at hne
  obtain ⟨b, hb, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨(R.summand_order i l b hb h).1, fun he => R.entry_pos i l he ⟨_, hb, h⟩⟩

end PositiveCharacters.LocalRows

namespace PositiveCharacters.Products
variable {V : Type} {I : Type k} {X : Type x} {χ : I → X → ℂ} {c : I → ℝ}
  (R : Products.{k,x,d,e} V χ c)

private def inside (i : I) : ↥R.indices :=
  if hi : i ∈ R.indices then ⟨i, hi⟩ else ⟨_, R.nonempty.choose_spec⟩

private theorem inside_val (l : ↥R.indices) : R.inside l.val = l := by
  simp only [inside, dite_eq_left l.property]

private theorem ordinary :
    ∃ B : OrbitBlock V χ c, B.indices = R.indices ∧ B.S = R.S ∧
      ∀ i φ, (B.probe i).eval φ = φ (R.test (R.inside i)) := by
  let J := ↥R.indices
  let _ : Nonempty J := ⟨⟨_, R.nonempty.choose_spec⟩⟩
  obtain ⟨code, hinj⟩ := Countable.exists_injective_nat (J × J)
  let read := Function.invFun code
  have decode : ∀ a, read (code a) = a := Function.leftInverse_invFun hinj
  let terms (i : I) := Finset.univ.image fun l : J => code (R.inside i, l)
  have mem (i : I) (l : J) : code (R.inside i, l) ∈ terms i :=
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  let probe : I → Probe X := fun i => ⟨1, fun _ => R.test (R.inside i), fun _ => 1⟩
  have eval (i : I) (φ : X → ℂ) : (probe i).eval φ = φ (R.test (R.inside i)) := by
    simp [probe, Probe.eval]
  refine ⟨{
    indices := R.indices
    S := R.S
    Rank := ℝ ×ₗ ℕᵒᵈ
    weight := fun i q => (R.rows q).weight (R.inside i)
    probe := probe
    outside := ?_
    terms := terms
    source := fun b => (read b).2.val
    n := fun b q => (R.rows q).entry ((R.rows q).leading (read b).1) (read b).2
    mult := fun b => R.mult (read b).2
    entries := ?_
    positive := fun _ _ b _ => ⟨(read b).2.property, R.positive _⟩
    diagonal := ?_
    triangular := ?_ }, rfl, rfl, eval⟩
  · intro i _ l hl
    rw [eval]
    exact R.outside _ _ hl
  · intro i _ l hl
    let a : J := ⟨l, hl⟩
    rw [eval, Finset.sum_eq_single_of_mem _ (mem i a)]
    · simp only [decode, show a.val = l from rfl, ite_true]
      exact R.factors _ a
    · intro b hb hne
      obtain ⟨l', _, rfl⟩ := Finset.mem_image.mp hb
      rw [decode, ite_eq_right]
      exact fun he => hne (congrArg (fun z => code (R.inside i, z)) (Subtype.ext he : l' = a))
  · intro i hi
    let a : J := ⟨i, hi⟩
    refine ⟨_, mem i a, ?_⟩
    rw [decode, show R.inside i = a from R.inside_val a]
    exact ⟨rfl, fun q => (LocalRows.diagonal _ _).ne'⟩
  · intro i _ b hb q
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hb
    simp only [decode, R.inside_val]
    exact (R.rows q).entry_order _ _

end PositiveCharacters.Products

open PositiveCharacters

theorem orbitProducts :
    OrbitProductsStatement.{u, i, r, k, z, x, d, e, s, h, m, j, v, w, t, o, p} := by
  refine ⟨fun R => ⟨R.term_order, R.leading_trivial, R.diagonal⟩, ?_, ?_⟩
  · intro V I X χ c R
    obtain ⟨B, hi, hs, _⟩ := R.ordinary
    exact ⟨B, hi, hs⟩
  · intro F _ _ G _ W _ _ D L a C A B E P U R T
    obtain ⟨M, hi, hs, he⟩ := R.ordinary
    let probe : E.I → FamilySystem.Expansion.Probe B P := fun i =>
      ⟨1, fun _ => R.test (R.inside i), fun _ => T.here (R.inside i),
        fun _ => T.away (R.inside i), fun _ => T.product _, fun _ => 1⟩
    have eval (i : E.I) (φ : B.Fam → ℂ) : (probe i).eval φ = (M.probe i).eval φ := by
      rw [he]
      simp [probe, FamilySystem.Expansion.Probe.eval]
    refine ⟨{
      indices := M.indices
      S := M.S
      Rank := M.Rank
      order := M.order
      weight := M.weight
      probe := probe
      kills := ?_
      outside := ?_
      terms := M.terms
      source := M.source
      n := M.n
      mult := M.mult
      entries := ?_
      positive := M.positive
      diagonal := M.diagonal
      triangular := M.triangular }, hi, hs⟩
    · intro i _ τ hτ hn d
      have hz : P.Θ τ (T.here (R.inside i)) = 0 := by
        rcases T.row τ hτ hn with h | ⟨o, ho, z, h⟩
        · exact h _
        rw [h, ite_eq_right]
        exact fun heq => ho (heq.symm ▸ (R.rows T.q).leading_trivial _)
      simp [probe, hz]
    · intro i hi l hl
      rw [eval]
      exact M.outside i hi l hl
    · intro i hi l hl
      rw [eval]
      exact M.entries i hi l hl

end Langlands.Stabilization.Global
