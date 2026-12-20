import Langlands.Endoscopy.Real.ProductCMForms

/-! # The two standard factors at finite places -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Parameter

universe u
variable {K : Type u} [Field K] [NumberField K] {v : FinitePlace K} {s : Shape}

namespace Matching

variable {I J : Type} {ε : ℂ} {ψ : I → Quasi v}

/-- Change the enumeration of the paired coordinates. -/
def reindex (M : Matching ψ ε) (e : J ≃ I) : Matching (ψ ∘ e) ε where
  sign := M.sign
  mate j := e.symm (M.mate (e j))
  twice j := by simp [M.twice (e j)]
  coeff := M.coeff ∘ e
  flip j := by simp [M.flip]
  reciprocal j x := by simp [M.reciprocal]

/-- Direct sum for a common sign. -/
def sum {A : I → Type} (φ : ∀ i, A i → Quasi v) (hε : ε = 1 ∨ ε = -1)
    (M : ∀ i, Matching (φ i) ε) : Matching (fun j : Σ i, A i => φ j.1 j.2) ε where
  sign := hε
  mate j := ⟨j.1, (M j.1).mate j.2⟩
  twice := by rintro ⟨i,j⟩; exact congrArg (Sigma.mk i) ((M i).twice j)
  coeff j := (M j.1).coeff j.2
  flip j := (M j.1).flip j.2
  reciprocal j := (M j.1).reciprocal j.2

/-- A quadratic twist preserves the form. -/
def twist (M : Matching ψ ε) (η : Quasi v) (h : ∀ x, η x * η x = 1) :
    Matching (fun i => η * ψ i) ε where
  sign := M.sign
  mate := M.mate
  twice := M.twice
  coeff := M.coeff
  flip := M.flip
  reciprocal i x := by
    rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply, mul_mul_mul_comm,
      h, M.reciprocal, one_mul]

end Matching

/-- The orthogonal factor includes all lines. -/
abbrev OrthogonalSide (s : Shape) := {i : s.I // s.kind i ≠ .symplectic}

abbrev SIndex (s : Shape) := Σ i : Symplectic s, Fin (s.rank i.1)
abbrev OIndex (s : Shape) := Σ i : OrthogonalSide s, Fin (s.rank i.1)

theorem card_SIndex (s : Shape) : Fintype.card (SIndex s) = s.NS := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => s.kind i = .symplectic)
    (p := fun i => s.kind i = .symplectic) (by simp) (fun i => (s.rank i : ℕ)),
    Finset.sum_filter, Shape.NS]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h => rw [Shape.rank, h]; rfl
  · rfl

theorem card_OIndex (s : Shape) : Fintype.card (OIndex s) = s.NO := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => s.kind i ≠ .symplectic)
    (p := fun i => s.kind i ≠ .symplectic) (by simp) (fun i => (s.rank i : ℕ)),
    Finset.sum_filter, Shape.NO]
  simp only [ne_eq, ite_not]

theorem NS_even (s : Shape) : Even s.NS := by
  refine ⟨∑ i, if s.kind i = .symplectic then 1 else 0, ?_⟩
  rw [← Finset.sum_add_distrib, Shape.NS]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

/-- Pull a character back along the Weil projection and arithmetic reciprocity. -/
def onSource (e : RecAt v) (η : Quasi v) : LSource .nonarchimedean (WeilAt v) →* ℂˣ :=
  (η.comp (artinHom v e)).toMonoidHom.comp (weilProj .nonarchimedean (WeilAt v))

theorem det_diagonal {n : ℕ} (e : RecAt v) (ψ : Fin n → Quasi v) (η : Quasi v)
    (h : ∀ x, ∏ i, ψ i x = η x) :
    Matrix.GeneralLinearGroup.det.comp (diagonalRep e ψ).val = onSource e η := by
  apply MonoidHom.ext
  rintro ⟨w,d⟩
  apply Units.ext
  change ((diagonalRep e ψ).val (w,d)).val.det = (η (artin v e w) : ℂ)
  rw [diagonalRep_det, ← h]
  exact (map_prod (Units.coeHom ℂ) (fun i => ψ i (artin v e w)) Finset.univ).symm

namespace Family

variable (F : Family K (Negative s))
  {χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E}
  (P : ∀ i, (F.planes.ext i).LocalPair v (χ i)) (a : Symplectic s → ℂˣ)

def sChar (j : SIndex s) := F.coordinates P a j.1.1 j.2
def oChar (j : OIndex s) := F.coordinates P a j.1.1 j.2

def sMatching : Matching (F.sChar P a) (-1) :=
  Matching.sum (fun i : Symplectic s => F.coordinates P a i.1) (.inr rfl)
    fun i => by simpa only [formSign, ite_eq_left i.2] using F.matching P a i.1

def oMatching : Matching (F.oChar P a) 1 :=
  Matching.sum (fun i : OrthogonalSide s => F.coordinates P a i.1) (.inl rfl)
    fun i => by simpa only [formSign, ite_eq_right i.2] using F.matching P a i.1

theorem sChar_prod (x : (FiniteCompletion K v)ˣ) : ∏ j, F.sChar P a j x = 1 := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_eq_one
  intro i _
  exact ((F.coordinates_spec P a i.1).1 x).trans (by rw [F.rowDet_of_symplectic i.2]; rfl)

theorem oChar_prod (x : (FiniteCompletion K v)ˣ) :
    ∏ j, F.oChar P a j x = F.productDet.finiteComponent v x := by
  rw [← one_mul (∏ j, F.oChar P a j x), ← F.sChar_prod P a x,
    Fintype.prod_sigma, Fintype.prod_sigma]
  refine (Fintype.prod_subtype_mul_prod_subtype (fun i => s.kind i = .symplectic)
    (fun i => ∏ j, F.coordinates P a i j x)).trans ?_
  change _ = F.productDet (finiteClassInclusion K v x)
  rw [productDet_apply]
  exact Finset.prod_congr rfl (fun i _ => (F.coordinates_spec P a i).1 x)

theorem eta_sq (x : (FiniteCompletion K v)ˣ) :
    F.productDet.finiteComponent v x * F.productDet.finiteComponent v x = 1 := by
  have h := F.productDet_sq
  rw [sq] at h
  exact congrArg (fun ξ : HeckeCharacter K => ξ (finiteClassInclusion K v x)) h

/-- Remove the quadratic twist of the standard embedding in odd orthogonal dimension. -/
def spChar (j : OIndex s) : Quasi v := F.productDet.finiteComponent v * F.oChar P a j

theorem embed_spChar (j : OIndex s) :
    F.productDet.finiteComponent v * F.spChar P a j = F.oChar P a j := by
  ext x
  rw [spChar, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply,
    ← mul_assoc, F.eta_sq, one_mul]

theorem spChar_prod (h : Odd s.NO) (x : (FiniteCompletion K v)ˣ) : ∏ j, F.spChar P a j x = 1 := by
  simp only [spChar, ContinuousMonoidHom.mul_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, card_OIndex, oChar_prod]
  obtain ⟨m, hm⟩ := h
  rw [hm, pow_add, pow_mul, sq, F.eta_sq, one_pow, one_mul, pow_one, F.eta_sq]

variable {m : ℕ} (e : RecAt v)

theorem forOddSO (r : Fin (2 * m) ≃ SIndex s) :
    ForOddSO m (diagonalRep e (F.sChar P a ∘ r)).val := by
  refine ⟨((F.sMatching P a).reindex r).parity e, ?_⟩
  have h := det_diagonal e (F.sChar P a ∘ r) 1 (fun x =>
    (Equiv.prod_comp r (fun j => F.sChar P a j x)).trans (F.sChar_prod P a x))
  exact h

theorem forEvenO (r : Fin (2 * m) ≃ OIndex s) :
    ForEvenO m (onSource e (F.productDet.finiteComponent v))
      (diagonalRep e (F.oChar P a ∘ r)).val := by
  refine ⟨((F.oMatching P a).reindex r).parity e, ?_⟩
  exact det_diagonal e _ _ fun x =>
    (Equiv.prod_comp r (fun j => F.oChar P a j x)).trans (F.oChar_prod P a x)

theorem forEvenO_discriminant [NumberField.IsTotallyReal K] (r : Fin (2 * m) ≃ OIndex s) :
    ForEvenO m (onSource e ((quadraticCharacter F.discriminant).finiteComponent v))
      (diagonalRep e (F.oChar P a ∘ r)).val := by
  rw [← F.productDet_eq_character]
  exact F.forEvenO P a e r

theorem forSp (r : Fin (2 * m + 1) ≃ OIndex s) :
    ForSp m (diagonalRep e (F.spChar P a ∘ r)).val := by
  have ho : Odd s.NO := ⟨m, (card_OIndex s).symm.trans
    ((Fintype.card_congr r.symm).trans (Fintype.card_fin _))⟩
  have B : Matching (F.spChar P a) 1 :=
    (F.oMatching P a).twist (F.productDet.finiteComponent v) F.eta_sq
  refine ⟨(B.reindex r).parity e, ?_⟩
  exact det_diagonal e (F.spChar P a ∘ r) 1 (fun x =>
    (Equiv.prod_comp r (fun j => F.spChar P a j x)).trans (F.spChar_prod P a ho x))

end Family

/-- Enumerations of the two factors in the dimensions of the dual groups. -/
def enumerateS (s : Shape) : Fin (2 * (s.NS / 2)) ≃ SIndex s :=
  (Fintype.equivFinOfCardEq ((card_SIndex s).trans (by
    obtain ⟨m, hm⟩ := NS_even s
    omega))).symm

def enumerateEven (h : Even s.NO) : Fin (2 * (s.NO / 2)) ≃ OIndex s :=
  (Fintype.equivFinOfCardEq ((card_OIndex s).trans (by
    obtain ⟨m, hm⟩ := h
    omega))).symm

def enumerateOdd (h : Odd s.NO) : Fin (2 * (s.NO / 2) + 1) ≃ OIndex s :=
  (Fintype.equivFinOfCardEq ((card_OIndex s).trans (by
    obtain ⟨m, hm⟩ := h
    omega))).symm

end Langlands.Endoscopy.Real.ProductGlobalization.CM
