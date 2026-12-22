import Langlands.Endoscopy.Real.ProductRealIrreducible
import Langlands.Endoscopy.Real.ProductRealOrientedSpectrum

/-! # Orthogonal blocks, finite centralizers and the zero weight -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Matrix CM Cartan

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

namespace MatchesOrthogonal

private def splitColumns {n : ℕ} (q : Fin n ≃ OIndex s) :
    (Fin n → ℂ) ≃ₗ[ℂ] (∀ i : OrthogonalSide s, Fin (s.rank i.val) → ℂ) where
  toFun v i a := v (q.symm ⟨i,a⟩)
  invFun v a := v (q a).1 (q a).2
  left_inv v := by funext a; simp
  right_inv v := by
    funext i a
    exact congrArg (fun p : OIndex s => v p.1 p.2) (q.apply_symm_apply ⟨i,a⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    ∃ E : EvenOrthogonal.Space m ℂ ≃ₗ[ℂ] (∀ i : OrthogonalSide s, Fin (s.rank i.val) → ℂ),
      ∀ w v i, E ((φ.toFull w).val v) i = rowAction (s.kind i.val) (k i.val) w (E v i) := by
  let q := (Fintype.equivFin (OIndex s)).symm
  obtain ⟨α,β,ha,hb,hp⟩ := hx.assembled (enumerateS s) q
  have hi : IsOrthogonalImage φ.toFull β := by
    refine IsOrthogonalImage.iff_trace.mpr ⟨h.1,fun w => ?_⟩
    rw [h.2 w, hp.project rfl (ha.odd_circle hx) (hb.even_circle hx), MonoidHom.one_apply,
      Units.val_one, one_mul]
  obtain ⟨e,he⟩ := hi
  refine ⟨e.trans (splitColumns q),fun w v i => ?_⟩
  rw [LinearEquiv.trans_apply, he, hb w]
  funext a
  exact Blocks.matrix_mulVec q (fun j : OrthogonalSide s =>
    ((rowRep (s.kind j.val) (k j.val)).val w).val) (e v) i a

/-- Decompose the section into its original orthogonal rows with their given indices. -/
def blocks (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    OrthogonalBlocks φ.toFull (OrthogonalSide s) where
  dim i := s.rank i.val
  pos i := (s.rank i.val).property
  block i := (rowRep (s.kind i.val) (k i.val)).val
  irreducible i := rowAction_irreducible (hx.weights i.val)
  distinct i j hij := hx.rowAction_distinct (fun e => hij (Subtype.ext e))
  parity i := by
    have hp := rowRep_parity (hx.weights i.val)
    rw [ite_eq_right i.property] at hp
    exact hp
  coord := (h.coordinates hx).choose
  equivariant := (h.coordinates hx).choose_spec

theorem signs (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    (h.blocks hx).SignDescription :=
  (orthogonalBlockCentralizer φ.toFull (h.blocks hx)).2.2.2.2.2

theorem finite_full (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    Finite (fullParameterCentralizer φ.toFull) :=
  (orthogonalBlockCentralizer φ.toFull (h.blocks hx)).2.2.1

theorem finite_dual (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    Finite φ.dualCentralizer := by
  rw [((orthogonalSection m χ).2 φ).1]
  exact (orthogonalBlockCentralizer φ.toFull (h.blocks hx)).2.2.2.1

theorem stable_iff_line (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    φ.Stable ↔ Nonempty (Lines s) := by
  rw [← ((orthogonalSection m χ).2 φ).2.2.2,
    (orthogonalBlockCentralizer φ.toFull (h.blocks hx)).2.2.2.2.1]
  change (∃ i : OrthogonalSide s, Odd (s.rank i.val : ℕ)) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.val,?_⟩
    unfold Shape.rank at hi
    cases he : s.kind i.val with
    | line ε => rfl
    | orthogonal | symplectic =>
      rw [he] at hi
      exact ((by decide : ¬Odd (2 : ℕ)) hi).elim
  · rintro ⟨i⟩
    refine ⟨⟨i.val,by rw [i.property]; simp⟩,?_⟩
    change Odd ((s.kind i.val).rank : ℕ)
    rw [i.property]
    exact odd_one

theorem stable_iff_two_lines (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    φ.Stable ↔ Fintype.card (Lines s) = 2 := by
  rw [h.stable_iff_line hx, ← Fintype.card_pos_iff]
  have := hx.lines_le_two
  have := Cartan.count s
  have := h.degree hx
  omega

theorem stable_iff_zero (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    {e : Index s → ℤ} (he : SignedSpectrum x e) : φ.Stable ↔ ∃ i, e i = 0 := by
  have hcard : Fintype.card (Index s) = s.NO / 2 := Fintype.card_fin _
  have hd := h.degree hx
  have hc := Cartan.count s
  have hr := hx.chamber.range_eq hx he
  rw [h.stable_iff_line hx, ← Fintype.card_pos_iff]
  suffices hw : 0 < Fintype.card (Lines s) ↔ 0 ∈ Set.range hx.chamber.weight by
    rw [hw, hr]
    simp [Set.mem_range]
  constructor
  · intro hl
    by_contra hz
    have hs : Function.Surjective hx.chamber.place := by
      intro j
      by_contra hj
      exact hz ⟨j,hx.chamber.extra j hj⟩
    have := Fintype.card_le_of_surjective _ hs
    omega
  · rintro ⟨j,hj⟩
    by_contra! hn
    have hs : Function.Bijective hx.chamber.place := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hx.chamber.place.injective,by omega⟩
    obtain ⟨i,rfl⟩ := hs.surjective j
    rw [hx.chamber.plane] at hj
    exact (hx.halves.1 i).ne' hj

theorem both_iff_zero (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    {e : Index s → ℤ} (he : SignedSpectrum x e) :
    OrientedSpectrum φ e ∧ OrientedSpectrum φ (TorusCocycle.outerExponent (h.degree hx) e) ↔
      ∃ i, e i = 0 :=
  (OrientedSpectrum.and_reflected h hx he).trans (h.stable_iff_zero hx he)

end MatchesOrthogonal
end Langlands.Endoscopy.Real.ProductGlobalization
