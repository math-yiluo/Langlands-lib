import Langlands.Endoscopy.Real.ProductCMRows
import Langlands.Endoscopy.Real.ProductCMModel

/-! # Finite standard coordinates for the whole product -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Parameter Parameter.GlobalGL
open NumberField (IsTotallyReal)

universe u
variable {K : Type u} [Field K] [NumberField K] {s : Shape} {v : FinitePlace K}

abbrev Symplectic (s : Shape) := {i : s.I // s.kind i = .symplectic}

/-- An unramified determinant-one pair in arithmetic Artin coordinates. -/
def inversePair (v : FinitePlace K) (a : ℂˣ) : Fin 2 → Quasi v :=
  ![orderCharacter v a, orderCharacter v a⁻¹]

theorem inversePair_det (a : ℂˣ) (x : (FiniteCompletion K v)ˣ) :
    ∏ j, inversePair v a j x = 1 := by
  rw [Fin.prod_univ_two]
  change orderCharacter v a x * orderCharacter v a⁻¹ x = 1
  rw [orderCharacter_apply, orderCharacter_apply, inv_zpow, mul_inv_cancel]

theorem inversePair_unramified (a : ℂˣ) (j : Fin 2) : Unramified (inversePair v a j) := by
  fin_cases j
  · exact unramified_orderCharacter v a
  · exact unramified_orderCharacter v a⁻¹

theorem inversePair_inv (e : RecAt v) (a : ℂˣ) :
    lClassOf (diagonalRep e (inversePair v a⁻¹)) = lClassOf (diagonalRep e (inversePair v a)) := by
  have he : inversePair v a⁻¹ = inversePair v a ∘ Equiv.swap 0 1 := by
    funext j
    fin_cases j <;> simp [inversePair]
  rw [he, diagonalRep_perm]

/-- Use the determinant on a line, the local CM pair on an orthogonal plane
and a reciprocal pair on a symplectic plane. -/
def block (c : Kind) (η : Quasi v) : (c = .orthogonal → Fin 2 → Quasi v) →
    (c = .symplectic → ℂˣ) → Fin c.rank → Quasi v :=
  match c with
  | .line _ => fun _ _ _ => η
  | .orthogonal => fun P _ => P rfl
  | .symplectic => fun _ a => inversePair v (a rfl)

private theorem block_spec (c : Kind) (η : Quasi v)
    (P : c = .orthogonal → Fin 2 → Quasi v) (a : c = .symplectic → ℂˣ)
    (hp : ∀ h x, ∏ j, P h j x = η x)
    (hr : ∀ h j, ¬ Unramified (P h j) ↔ j = 1 ∧ ¬ Unramified η)
    (hs : c = .symplectic → η = 1) :
    (∀ x, ∏ j, block c η P a j x = η x) ∧
    {j | ¬ Unramified (block c η P a j)}.Subsingleton ∧
    ((∃ j, ¬ Unramified (block c η P a j)) ↔ ¬ Unramified η) := by
  cases c with
  | line ε =>
    refine ⟨fun x => ?_, ?_, fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
    · change ∏ _ : Fin 1, η x = η x
      rw [Fin.prod_univ_one]
    · exact fun i _ j _ => Subsingleton.elim (α := Fin 1) i j
  | orthogonal =>
    refine ⟨hp rfl, ?_, ?_⟩
    · intro i hi j hj
      exact ((hr rfl i).mp hi).1.trans ((hr rfl j).mp hj).1.symm
    · exact ⟨fun ⟨j, h⟩ => ((hr rfl j).mp h).2, fun h => ⟨1, (hr rfl 1).mpr ⟨rfl, h⟩⟩⟩
  | symplectic =>
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [hs rfl]
      exact inversePair_det (a rfl) x
    · exact fun i h => (h (inversePair_unramified (a rfl) i)).elim
    · have hu : Unramified η := by rw [hs rfl]; exact fun _ => rfl
      exact iff_of_false (fun ⟨j, h⟩ => h (inversePair_unramified (a rfl) j)) (not_not.mpr hu)

private theorem block_congr (c : Kind) (η : Quasi v) (e : RecAt v)
    (P Q : c = .orthogonal → Fin 2 → Quasi v) (a b : c = .symplectic → ℂˣ)
    (hp : ∀ h, lClassOf (diagonalRep e (P h)) = lClassOf (diagonalRep e (Q h)))
    (ha : ∀ h, b h = a h ∨ b h = (a h)⁻¹) :
    lClassOf (diagonalRep e (block c η P a)) = lClassOf (diagonalRep e (block c η Q b)) := by
  cases c with
  | line => rfl
  | orthogonal => exact hp rfl
  | symplectic =>
    change lClassOf (diagonalRep e (inversePair v (a rfl))) =
      lClassOf (diagonalRep e (inversePair v (b rfl)))
    rcases ha rfl with h | h
    · rw [h]
    · rw [h, inversePair_inv]

namespace Family

variable (F : Family K (Negative s))
  {χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E}
  (P : ∀ i, (F.planes.ext i).LocalPair v (χ i)) (a : Symplectic s → ℂˣ)

def coordinates (i : s.I) : Fin (s.rank i) → Quasi v :=
  block (s.kind i) ((F.rowDet i).finiteComponent v)
    (fun h => (P ⟨i, h⟩).coord) (fun h => a ⟨i, h⟩)

theorem coordinates_spec (i : s.I) :
    (∀ x, ∏ j, F.coordinates P a i j x = (F.rowDet i).finiteComponent v x) ∧
    {j | ¬ Unramified (F.coordinates P a i j)}.Subsingleton ∧
    ((∃ j, ¬ Unramified (F.coordinates P a i j)) ↔ ¬ Unramified ((F.rowDet i).finiteComponent v)) := by
  apply block_spec
  · intro h x
    rw [show F.rowDet i = _ from F.rowDet_of_plane ⟨i, h⟩]
    exact (P ⟨i, h⟩).det x
  · intro h j
    rw [show F.rowDet i = _ from F.rowDet_of_plane ⟨i, h⟩,
      AuxiliaryField.determinant_unramified, not_not]
    exact (P ⟨i, h⟩).ramified j
  · intro h
    rw [F.rowDet_of_symplectic h]
    rfl

theorem coordinates_sparse :
    {b : (i : s.I) × Fin (s.rank i) | ¬ Unramified (F.coordinates P a b.1 b.2)}.Subsingleton := by
  rintro ⟨i, x⟩ hx ⟨j, y⟩ hy
  have hij := F.rowDet_sparse v ((F.coordinates_spec P a i).2.2.mp ⟨x, hx⟩)
    ((F.coordinates_spec P a j).2.2.mp ⟨y, hy⟩)
  subst j
  exact congrArg (Sigma.mk i) ((F.coordinates_spec P a i).2.1 hx hy)

theorem mem_exceptional_coord : v ∈ F.exceptional ↔
    ∃ i j, ¬ Unramified (F.coordinates P a i j) := by
  rw [F.mem_exceptional_row]
  exact exists_congr fun i => (F.coordinates_spec P a i).2.2.symm

def finiteRows (e : RecAt v) : Rows s (LocalLabel .nonarchimedean (WeilAt v)) :=
  fun i => lClassOf (diagonalRep e (F.coordinates P a i))

theorem finiteRows_eq (e : RecAt v) (Q : ∀ i, (F.planes.ext i).LocalPair v (χ i))
    {b : Symplectic s → ℂˣ} (hb : ∀ i, b i = a i ∨ b i = (a i)⁻¹) :
    F.finiteRows P a e = F.finiteRows Q b e := by
  funext i
  apply block_congr
  · exact fun h => (P ⟨i, h⟩).parameter_eq e (Q ⟨i, h⟩)
  · exact fun h => hb ⟨i, h⟩

variable [IsTotallyReal K] {H : Setting s K} (g : Lift H)

theorem finiteCondition (hd : g.det = F.rowDet) (he : F.exceptional ⊆ g.exceptional)
    (hc : ∀ i, F.finiteRows P a (H.recMap v) i = H.finite v _ (g.row i)) :
    FiniteCondition g v := by
  rw [finiteCondition_iff]
  refine ⟨F.coordinates P a, fun i => ⟨hc i, ?_⟩, F.coordinates_sparse P a, ?_⟩
  · rw [hd]
    exact fun x => ((F.coordinates_spec P a i).1 x).symm
  · intro hv i j
    exact by_contradiction fun h => hv (he ((F.mem_exceptional_coord P a).mpr ⟨i, j, h⟩))

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
