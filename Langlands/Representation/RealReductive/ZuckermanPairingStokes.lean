import Langlands.Representation.RealReductive.ZuckermanPairingCalculus

/-! # A relative Stokes formula for exterior pairings -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman.CochainFamily

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⋆[ℂ] L) (s : LieSubalgebra ℂ L)

local notation "C" => CochainFamily L V
local notation "P" => Pairing L V

/-- Evaluation of the two constant terms against a coefficient pairing. -/
def constantPair (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : P where
  toFun f := {
    toFun g := B (f 0 Fin.elim0) (g 0 Fin.elim0)
    map_add' _ _ := map_add _ _ _
    map_smul' c g := map_smulₛₗ _ c (g 0 Fin.elim0) }
  map_add' f g := LinearMap.ext fun _ => by simp
  map_smul' c f := LinearMap.ext fun _ => by simp

theorem constantPair_apply (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (f g : C) :
    constantPair B f g = B (f 0 Fin.elim0) (g 0 Fin.elim0) := rfl

/-- Successive insertions into the two slots. -/
def word (l : List L) : Module.End ℂ P := (l.map (insertPair σ)).prod

@[simp] theorem word_nil (p : P) : word σ [] p = p := rfl

theorem word_cons (X : L) (l : List L) (p : P) :
    word σ (X :: l) p = insertPair σ X (word σ l p) := rfl

theorem word_singleton (X : L) (p : P) : word σ [X] p = insertPair σ X p := rfl


theorem word_append (l r : List L) (p : P) : word σ (l ++ r) p = word σ l (word σ r p) := by
  simp only [word, List.map_append, List.prod_append, Module.End.mul_apply]

private theorem word_insert (l : List L) (X : L) (p : P) :
    word σ l (insertPair σ X p) = (-1 : ℂ) ^ l.length • insertPair σ X (word σ l p) := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    rw [word_cons, ih, map_smul, insertPair_swap, List.length_cons, pow_succ,
      ← smul_smul, neg_one_smul, word_cons]

theorem insertPair_word_of_mem (l : List L) {X : L} (h : X ∈ l) (p : P) :
    insertPair σ X (word σ l p) = 0 := by
  induction l with
  | nil => simp at h
  | cons Y l ih =>
    rw [word_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact insertPair_sq σ _ _
    · rw [insertPair_swap, ih hm, map_zero, neg_zero]

/-- For each pair, the bracket has no component in either indexed direction
modulo the relative subalgebra and the span of the remaining entries. -/
def IsBracketList (l : List L) : Prop :=
  ∀ X ∈ l, ∀ Y ∈ l, ⁅X,Y⁆ ∈ s.toSubmodule ⊔
    Submodule.span ℂ {Z | Z ∈ l ∧ Z ≠ X ∧ Z ≠ Y}

variable {s σ} {f g : CochainFamily L V} (hf : ∀ X ∈ s, ins X f = 0) (hg : ∀ X ∈ s, ins (σ X) g = 0)

include hf hg in
private theorem word_bracket (l r : List L) (p : P) {Y : L}
    (h : Y ∈ s.toSubmodule ⊔ Submodule.span ℂ {Z | Z ∈ l ++ r}) :
    word σ l (insertPair σ Y (word σ r p)) f g = 0 := by
  rw [word_insert, LinearMap.smul_apply, LinearMap.smul_apply, ← word_append]
  apply smul_eq_zero_of_right
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
  rw [insertPair_add, LinearMap.add_apply, LinearMap.add_apply]
  have he : insertPair σ y (word σ (l ++ r) p) = 0 := by
    clear h
    induction hy using Submodule.span_induction with
    | mem Z hZ => exact insertPair_word_of_mem σ _ hZ p
    | zero =>
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      rw [insertPair_apply, map_zero, show (ins (0 : L) : Module.End ℂ C) = 0 by
        apply LinearMap.ext; intro z; funext q; exact map_zero (z (q+1)).curryLeft]
      simp
    | add a b _ _ ha hb => rw [insertPair_add, ha, hb, add_zero]
    | smul c a _ ha => rw [insertPair_smul, ha, smul_zero]
  rw [he, insertPair_apply, hf x hx, hg x hx]
  simp

variable (hσ : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X, σ Y⁆) {p : Pairing L V} (hp : ∀ X, actPair π σ X p = 0)

include hf hg hp hσ in
private theorem word_act (X : L) (l r : List L)
    (hl : ∀ Y ∈ r, ⁅X,Y⁆ ∈ s.toSubmodule ⊔ Submodule.span ℂ {Z | Z ∈ l ++ r ∧ Z ≠ Y}) :
    word σ l (actPair π σ X (word σ r p)) f g = 0 := by
  induction r generalizing l with
  | nil => simp [hp]
  | cons Y r ih =>
    rw [word_cons, actPair_insertPair π σ hσ, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
    have hb : ⁅X,Y⁆ ∈ s.toSubmodule ⊔ Submodule.span ℂ {Z | Z ∈ l ++ r} := by
      refine (sup_le_sup_left (Submodule.span_mono ?_) s.toSubmodule) (hl Y (by simp))
      rintro Z ⟨hZ, hn⟩
      simp only [List.mem_append, List.mem_cons] at hZ ⊢
      tauto
    rw [word_bracket hf hg _ _ _ hb, sub_zero, ← word_singleton σ Y, ← word_append]
    apply ih
    intro Z hZ
    simpa only [List.append_assoc, List.singleton_append] using hl Z (List.mem_cons_of_mem _ hZ)

include hf hg hp hσ in
private theorem word_boundary (hd : boundary π p = 0) (l r : List L)
    (hl : ∀ X ∈ r, ∀ Y ∈ r, ⁅X,Y⁆ ∈ s.toSubmodule ⊔
      Submodule.span ℂ {Z | Z ∈ l ++ r ∧ Z ≠ X ∧ Z ≠ Y}) :
    word σ l (boundary π (word σ r p)) f g = 0 := by
  induction r generalizing l with
  | nil => simp [hd]
  | cons X r ih =>
    rw [word_cons, boundary_insertPair, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
    have ha : ∀ Y ∈ r, ⁅X,Y⁆ ∈ s.toSubmodule ⊔ Submodule.span ℂ {Z | Z ∈ l ++ r ∧ Z ≠ Y} := by
      intro Y hY
      refine (sup_le_sup_left (Submodule.span_mono ?_) s.toSubmodule)
        (hl X (by simp) Y (List.mem_cons_of_mem _ hY))
      rintro Z ⟨hZ, hn, hm⟩
      simp only [List.mem_append, List.mem_cons] at hZ ⊢
      refine ⟨?_, hm⟩
      tauto
    rw [word_act π hf hg hσ hp X l r ha, ← word_singleton σ X, ← word_append]
    rw [ih, sub_zero]
    intro Y hY Z hZ
    simpa only [List.append_assoc, List.singleton_append] using
      hl Y (List.mem_cons_of_mem _ hY) Z (List.mem_cons_of_mem _ hZ)

variable (σ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

/-- The exterior pairing on a list of arguments, conjugating the arguments
passed to the second cochain. -/
def exteriorPair (l : List L) : P := word σ l (constantPair B)

@[simp] theorem exteriorPair_nil (f g : C) :
    exteriorPair σ B [] f g = B (f 0 Fin.elim0) (g 0 Fin.elim0) := rfl

theorem exteriorPair_cons (X : L) (l : List L) (f g : C) :
    exteriorPair σ B (X :: l) f g = exteriorPair σ B l (ins X f) g +
      exteriorPair σ B l (parity f) (ins (σ X) g) := rfl

include hf hg hσ in
/-- The graded sum of the two differentials pairs to zero on horizontal
cochains and a list with no bracket components in the two removed directions. -/
theorem exteriorPair_stokes (hB : ∀ X x y, B (π X x) y = -B x (π (σ X) y))
    {l : List L} (hl : IsBracketList s l) :
    exteriorPair σ B l (diff π f) g + exteriorPair σ B l (parity f) (diff π g) = 0 := by
  have hd : boundary π (constantPair B) = 0 := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    simp [boundary_apply, constantPair_apply, diff]
  have ha (X : L) : actPair π σ X (constantPair B) = 0 := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    simp [actPair_apply, constantPair_apply, deriv_apply, hB]
  exact word_boundary π hf hg hσ ha hd [] l hl

end Langlands.RealReductive.Zuckerman.CochainFamily
