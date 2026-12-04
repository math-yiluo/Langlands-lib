import Langlands.GroupScheme.Reductive.RootDatumRationalBase
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.LinearAlgebra.FiniteCartanClassification
import Langlands.LinearAlgebra.FiniteCartanDiagram

/-!
# Long simple roots of a pinned split group

For a split pinning whose based Cartan matrix is indecomposable, this module proves the
combinatorial facts about long simple roots used in Matsumoto's kernel theorem.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.LinearAlgebra.FiniteCartanMatrix

/-- Propagation along consecutive indices of an initial interval of `Fin n`. -/
private theorem fin_propagate {n : ℕ} (Q : Fin n → Prop) (m : ℕ)
    (hstep : ∀ a b : Fin n, a.val + 1 = b.val → b.val ≤ m → (Q a ↔ Q b))
    (x y : Fin n) (hx : x.val ≤ m) (hy : y.val ≤ m) (hQ : Q x) : Q y := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have key : ∀ t : ℕ, ∀ a : Fin n, a.val = t → a.val ≤ m → (Q a ↔ Q ⟨0, hn⟩) := by
    intro t
    induction t with
    | zero =>
      intro a ha _
      have : a = ⟨0, hn⟩ := Fin.ext ha
      rw [this]
    | succ t ih =>
      intro a ha hm
      have ht : t < n := by omega
      rw [← ih ⟨t, ht⟩ rfl (by simp; omega)]
      exact (hstep ⟨t, ht⟩ a (by simp; omega) hm).symm
  exact (key _ y rfl hy).mpr ((key _ x rfl hx).mp hQ)

section Families

variable {n : ℕ}

private theorem B_succ_left (a b : Fin n) (h : a.val + 1 = b.val) :
    CartanMatrix.B n b a = -1 := by
  simp only [CartanMatrix.B, Matrix.of_apply]
  split_ifs
  all_goals simp only [Fin.ext_iff] at *
  all_goals omega

private theorem B_succ_right (a b : Fin n) (h : a.val + 1 = b.val) (hb : b.val ≠ n - 1) :
    CartanMatrix.B n a b = -1 := by
  simp only [CartanMatrix.B, Matrix.of_apply]
  split_ifs
  all_goals simp only [Fin.ext_iff] at *
  all_goals omega

private theorem B_last (a b : Fin n) (h : a.val + 1 = b.val) (hb : b.val = n - 1) :
    CartanMatrix.B n a b = -2 := by
  simp only [CartanMatrix.B, Matrix.of_apply]
  split_ifs
  all_goals simp only [Fin.ext_iff] at *
  all_goals omega

private theorem C_succ_right (a b : Fin n) (h : a.val + 1 = b.val) :
    CartanMatrix.C n a b = -1 := by
  simp only [CartanMatrix.C, Matrix.of_apply]
  split_ifs
  all_goals simp only [Fin.ext_iff] at *
  all_goals omega

private theorem C_succ_left (a b : Fin n) (h : a.val + 1 = b.val) (hb : b.val ≠ n - 1) :
    CartanMatrix.C n b a = -1 := by
  simp only [CartanMatrix.C, Matrix.of_apply]
  split_ifs
  all_goals simp only [Fin.ext_iff] at *
  all_goals omega

private theorem C_last (a b : Fin n) (h : a.val + 1 = b.val) (hb : b.val = n - 1) :
    CartanMatrix.C n b a = -2 := by
  simp only [CartanMatrix.C, Matrix.of_apply]
  split_ifs
  all_goals simp only [Fin.ext_iff] at *
  all_goals omega

/-- In type `B n`, the maximal-length simple roots are linked by single bonds. -/
private theorem B_propagate (len : Fin n → ℤ) (hpos : ∀ a, 0 < len a) (hn : 2 ≤ n)
    (hlen : ∀ a b, CartanMatrix.B n b a * len a = CartanMatrix.B n a b * len b)
    (Q : Fin n → Prop) (x₀ x₁ : Fin n) (hx₀ : ∀ y, len y ≤ len x₀) (hx₁ : ∀ y, len y ≤ len x₁)
    (hQ : Q x₀) (hstep : ∀ x y, Q y → CartanMatrix.B n x y = -1 → Q x) : Q x₁ := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a.val + 1 = b.val := by simp [a, b]; omega
  have h1 := hlen a b
  rw [B_succ_left a b hab, B_last a b hab rfl] at h1
  have hb := hpos b
  have hsmall (x : Fin n) (hx : ∀ y, len y ≤ len x) : x.val ≤ n - 2 := by
    by_contra hc
    have hxb : x = b := Fin.ext (by simp [b]; omega)
    have := hx a
    rw [hxb] at this
    omega
  refine fin_propagate Q (n - 2) (fun c d hcd hd => ⟨fun hc => ?_, fun hd' => ?_⟩) x₀ x₁
    (hsmall x₀ hx₀) (hsmall x₁ hx₁) hQ
  · exact hstep d c hc (B_succ_left c d hcd)
  · exact hstep c d hd' (B_succ_right c d hcd (by omega))

/-- In type `C n`, the last simple root is the only one of maximal length. -/
private theorem C_propagate (len : Fin n → ℤ) (hpos : ∀ a, 0 < len a) (hn : 2 ≤ n)
    (hlen : ∀ a b, CartanMatrix.C n b a * len a = CartanMatrix.C n a b * len b)
    (Q : Fin n → Prop) (x₀ x₁ : Fin n) (hx₀ : ∀ y, len y ≤ len x₀) (hx₁ : ∀ y, len y ≤ len x₁)
    (hQ : Q x₀) : Q x₁ := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a.val + 1 = b.val := by simp [a, b]; omega
  have h1 := hlen a b
  rw [C_last a b hab rfl, C_succ_right a b hab] at h1
  have heq (x : Fin n) (hx : x.val ≤ n - 2) : len x = len a := by
    refine fin_propagate (fun y => len y = len a) (n - 2) (fun c d hcd hd => ?_) a x
      (by simp [a]) hx rfl
    have h2 := hlen c d
    rw [C_succ_left c d hcd (by omega), C_succ_right c d hcd] at h2
    constructor <;> intro h3 <;> omega
  have hlast (x : Fin n) (hx : ∀ y, len y ≤ len x) : x = b := by
    by_contra hc
    have hxv : x.val ≤ n - 2 := by
      have : x.val ≠ n - 1 := fun h' => hc (Fin.ext (by simp [b]; omega))
      omega
    have := hx b
    rw [heq x hxv] at this
    have := hpos a
    omega
  rw [hlast x₁ hx₁, ← hlast x₀ hx₀]
  exact hQ

/-- In type `F₄`, the maximal-length simple roots are the first two, linked by a single
bond. -/
private theorem F4_propagate (len : Fin 4 → ℤ) (hpos : ∀ a, 0 < len a)
    (hlen : ∀ a b, CartanMatrix.F₄ b a * len a = CartanMatrix.F₄ a b * len b)
    (Q : Fin 4 → Prop) (x₀ x₁ : Fin 4) (hx₀ : ∀ y, len y ≤ len x₀) (hx₁ : ∀ y, len y ≤ len x₁)
    (hQ : Q x₀) (hstep : ∀ x y, Q y → CartanMatrix.F₄ x y = -1 → Q x) : Q x₁ := by
  have h01 := hlen 0 1
  have h12 := hlen 1 2
  have h23 := hlen 2 3
  simp [CartanMatrix.F₄] at h01 h12 h23
  have hp := hpos 2
  have hsmall (x : Fin 4) (hx : ∀ y, len y ≤ len x) : x = 0 ∨ x = 1 := by
    have := hx 1
    fin_cases x
    all_goals simp at this ⊢
    all_goals omega
  have q01 : Q 0 → Q 1 := fun h => hstep 1 0 h (by simp [CartanMatrix.F₄])
  have q10 : Q 1 → Q 0 := fun h => hstep 0 1 h (by simp [CartanMatrix.F₄])
  rcases hsmall x₀ hx₀ with rfl | rfl <;> rcases hsmall x₁ hx₁ with rfl | rfl <;> tauto

/-- In type `G₂`, the first simple root is the only one of maximal length. -/
private theorem G2_propagate (len : Fin 2 → ℤ) (hpos : ∀ a, 0 < len a)
    (hlen : ∀ a b, CartanMatrix.G₂ b a * len a = CartanMatrix.G₂ a b * len b)
    (Q : Fin 2 → Prop) (x₀ x₁ : Fin 2) (hx₀ : ∀ y, len y ≤ len x₀) (hx₁ : ∀ y, len y ≤ len x₁)
    (hQ : Q x₀) : Q x₁ := by
  have h01 := hlen 0 1
  simp [CartanMatrix.G₂] at h01
  have hp := hpos 1
  have hsmall (x : Fin 2) (hx : ∀ y, len y ≤ len x) : x = 0 := by
    have := hx 0
    fin_cases x
    all_goals simp at this ⊢
    all_goals omega
  rw [hsmall x₁ hx₁, ← hsmall x₀ hx₀]
  exact hQ

/-- In type `B n` with `n ≥ 3`, a maximal-length simple root has a single bond. -/
private theorem B_unit (len : Fin n → ℤ) (hpos : ∀ a, 0 < len a) (hn : 3 ≤ n)
    (hlen : ∀ a b, CartanMatrix.B n b a * len a = CartanMatrix.B n a b * len b)
    (x₀ : Fin n) (hx₀ : ∀ y, len y ≤ len x₀) : ∃ y, CartanMatrix.B n x₀ y = -1 := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a.val + 1 = b.val := by simp [a, b]; omega
  have h1 := hlen a b
  rw [B_succ_left a b hab, B_last a b hab rfl] at h1
  have hb := hpos b
  have hsmall : x₀.val ≤ n - 2 := by
    by_contra hc
    have hxb : x₀ = b := Fin.ext (by simp [b]; omega)
    have := hx₀ a
    rw [hxb] at this
    omega
  by_cases hlt : x₀.val + 1 ≤ n - 2
  · exact ⟨⟨x₀.val + 1, by omega⟩, B_succ_right x₀ _ rfl (by simp; omega)⟩
  · exact ⟨⟨x₀.val - 1, by omega⟩, B_succ_left _ x₀ (by simp; omega)⟩

/-- In type `F₄`, a maximal-length simple root has a single bond. -/
private theorem F4_unit (len : Fin 4 → ℤ) (hpos : ∀ a, 0 < len a)
    (hlen : ∀ a b, CartanMatrix.F₄ b a * len a = CartanMatrix.F₄ a b * len b)
    (x₀ : Fin 4) (hx₀ : ∀ y, len y ≤ len x₀) : ∃ y, CartanMatrix.F₄ x₀ y = -1 := by
  have h01 := hlen 0 1
  have h12 := hlen 1 2
  have h23 := hlen 2 3
  simp [CartanMatrix.F₄] at h01 h12 h23
  have hp := hpos 2
  have := hx₀ 1
  fin_cases x₀
  · exact ⟨1, by simp [CartanMatrix.F₄]⟩
  · exact ⟨0, by simp [CartanMatrix.F₄]⟩
  all_goals (simp at this; omega)

/-- In type `G₂`, a maximal-length simple root has a triple bond to the other root. -/
private theorem G2_unit (len : Fin 2 → ℤ) (hpos : ∀ a, 0 < len a)
    (hlen : ∀ a b, CartanMatrix.G₂ b a * len a = CartanMatrix.G₂ a b * len b)
    (x₀ : Fin 2) (hx₀ : ∀ y, len y ≤ len x₀) :
    ∃ y, CartanMatrix.G₂ y x₀ = -1 ∧ CartanMatrix.G₂ x₀ y = -3 := by
  have h01 := hlen 0 1
  simp [CartanMatrix.G₂] at h01
  have hp := hpos 1
  have := hx₀ 0
  fin_cases x₀
  · exact ⟨1, by simp [CartanMatrix.G₂]⟩
  · simp at this; omega

private theorem A_simplyLaced (a b : Fin n) (hab : a ≠ b) :
    CartanMatrix.A n a b = 0 ∨ CartanMatrix.A n a b = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply, hab, ite_false]
  split_ifs <;> simp

private theorem D_simplyLaced (a b : Fin n) (hab : a ≠ b) :
    CartanMatrix.D n a b = 0 ∨ CartanMatrix.D n a b = -1 := by
  simp only [CartanMatrix.D, Matrix.of_apply, hab, ite_false]
  split_ifs <;> simp

private theorem E_simplyLaced (a b : Fin n) (hab : a ≠ b) :
    CartanMatrix.E n a b = 0 ∨ CartanMatrix.E n a b = -1 := by
  simp only [CartanMatrix.E, Matrix.of_apply, hab, ite_false]
  split_ifs <;> simp

private theorem B_two_eq_C_two (a b : Fin 2) :
    CartanMatrix.B 2 a b = CartanMatrix.C 2 (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) := by
  fin_cases a <;> fin_cases b <;> decide

end Families

section Abstract

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}

omit [DecidableEq I] in
private theorem simplyLaced_propagate (hI : M.IsIndecomposable)
    (hsl : ∀ i j, i ≠ j → M i j = 0 ∨ M i j = -1)
    (Q : I → Prop) (x₀ x₁ : I) (hQ : Q x₀) (hstep : ∀ x y, Q y → M x y = -1 → Q x) :
    Q x₁ := by
  by_contra h
  obtain ⟨i, j, hi, hj, hij⟩ := indecomposable_exists_crossing hI Q x₀ x₁ hQ h
  have hne : i ≠ j := fun e => hi (e ▸ hj)
  rcases hsl i j hne with e | e
  · exact hij e
  · exact hi (hstep i j hj e)

private theorem simplyLaced_unit (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    (hsl : ∀ i j, i ≠ j → M i j = 0 ∨ M i j = -1) (x₀ x₁ : I) (hx : x₁ ≠ x₀) :
    ∃ y, M x₀ y = -1 := by
  obtain ⟨i, j, hi, hj, hij⟩ :=
    indecomposable_exists_crossing hI (fun x => x = x₀) x₀ x₁ rfl hx
  have hj' : j = x₀ := hj
  have hi' : i ≠ x₀ := hi
  subst hj'
  have hji : M j i ≠ 0 := fun e => hij ((hM.zero_comm i j).mpr e)
  rcases hsl j i (Ne.symm hi') with e | e
  · exact absurd e hji
  · exact ⟨i, e⟩

omit [Fintype I] [DecidableEq I] in
private theorem transport_len {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ} (e : I ≃ Fin n)
    (he : ∀ i j, M i j = N (e i) (e j)) (len : I → ℤ)
    (hlen : ∀ i j, M j i * len i = M i j * len j) :
    ∀ a b, N b a * (len ∘ e.symm) a = N a b * (len ∘ e.symm) b := by
  intro a b
  have := hlen (e.symm a) (e.symm b)
  simpa only [he, Equiv.apply_symm_apply, Function.comp_apply] using this

omit [Fintype I] [DecidableEq I] in
private theorem transport_max {n : ℕ} (e : I ≃ Fin n) (len : I → ℤ) (x : I)
    (hx : ∀ y, len y ≤ len x) : ∀ y, (len ∘ e.symm) y ≤ (len ∘ e.symm) (e x) := by
  intro y
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx (e.symm y)

omit [Fintype I] [DecidableEq I] in
private theorem simplyLaced_of {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ} (e : I ≃ Fin n)
    (he : ∀ i j, M i j = N (e i) (e j)) (hN : ∀ a b, a ≠ b → N a b = 0 ∨ N a b = -1) :
    ∀ i j, i ≠ j → M i j = 0 ∨ M i j = -1 := by
  intro i j hij
  rw [he]
  exact hN _ _ (e.injective.ne hij)

omit [DecidableEq I] in
/-- In an indecomposable finite Cartan matrix with a length function, a property that passes
along every entry `-1` passes from one simple root of maximal length to every other one. -/
theorem maxLength_propagate (hI : M.IsIndecomposable)
    (htype : HasIrreducibleCartanType M) (len : I → ℤ) (hpos : ∀ i, 0 < len i)
    (hlen : ∀ i j, M j i * len i = M i j * len j)
    (Q : I → Prop) (x₀ x₁ : I) (hx₀ : ∀ y, len y ≤ len x₀) (hx₁ : ∀ y, len y ≤ len x₁)
    (hQ : Q x₀) (hstep : ∀ x y, Q y → M x y = -1 → Q x) : Q x₁ := by
  have hpos' {n : ℕ} (e : I ≃ Fin n) : ∀ a, 0 < (len ∘ e.symm) a := fun a => hpos _
  have back {n : ℕ} (e : I ≃ Fin n) (h : (Q ∘ e.symm) (e x₁)) : Q x₁ := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
  have start {n : ℕ} (e : I ≃ Fin n) : (Q ∘ e.symm) (e x₀) := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hQ
  have stepN {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ} (e : I ≃ Fin n)
      (he : ∀ i j, M i j = N (e i) (e j)) :
      ∀ x y, (Q ∘ e.symm) y → N x y = -1 → (Q ∘ e.symm) x := by
    intro x y hy hxy
    exact hstep _ _ hy (by rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hxy)
  rcases htype with ⟨n, -, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨n, -, e, he⟩ |
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact simplyLaced_propagate hI (simplyLaced_of e he A_simplyLaced) Q x₀ x₁ hQ hstep
  · exact back e (B_propagate _ (hpos' e) hn (transport_len e he len hlen) _ _ _
      (transport_max e len x₀ hx₀) (transport_max e len x₁ hx₁) (start e) (stepN e he))
  · exact back e (C_propagate _ (hpos' e) hn (transport_len e he len hlen) _ _ _
      (transport_max e len x₀ hx₀) (transport_max e len x₁ hx₁) (start e))
  · exact simplyLaced_propagate hI (simplyLaced_of e he D_simplyLaced) Q x₀ x₁ hQ hstep
  · exact simplyLaced_propagate hI (simplyLaced_of e he E_simplyLaced) Q x₀ x₁ hQ hstep
  · exact simplyLaced_propagate hI (simplyLaced_of e he E_simplyLaced) Q x₀ x₁ hQ hstep
  · exact simplyLaced_propagate hI (simplyLaced_of e he E_simplyLaced) Q x₀ x₁ hQ hstep
  · exact back e (F4_propagate _ (hpos' e) (transport_len e he len hlen) _ _ _
      (transport_max e len x₀ hx₀) (transport_max e len x₁ hx₁) (start e) (stepN e he))
  · exact back e (G2_propagate _ (hpos' e) (transport_len e he len hlen) _ _ _
      (transport_max e len x₀ hx₀) (transport_max e len x₁ hx₁) (start e))

/-- Outside the symplectic family, and in the presence of a second node `x₁ ≠ x₀` (rank at
least two), a node `x₀` of maximal length has a single bond, or a triple bond to a root of
the other length. In rank one (type `A₁`) the conclusion fails. -/
theorem maxLength_unit (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    (htype : HasIrreducibleCartanType M)
    (hns : ¬ ∃ n : ℕ, 2 ≤ n ∧ HasCartanMatrix M (CartanMatrix.C n))
    (len : I → ℤ) (hpos : ∀ i, 0 < len i) (hlen : ∀ i j, M j i * len i = M i j * len j)
    (x₀ x₁ : I) (hx : x₁ ≠ x₀) (hx₀ : ∀ y, len y ≤ len x₀) :
    (∃ y, M x₀ y = -1) ∨ (∃ y, M y x₀ = -1 ∧ M x₀ y = -3) := by
  have hpos' {n : ℕ} (e : I ≃ Fin n) : ∀ a, 0 < (len ∘ e.symm) a := fun a => hpos _
  rcases htype with ⟨n, -, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨n, -, e, he⟩ |
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inl (simplyLaced_unit hM hI (simplyLaced_of e he A_simplyLaced) x₀ x₁ hx)
  · by_cases h2 : n = 2
    · subst h2
      refine absurd ⟨2, le_rfl, e.trans (Equiv.swap 0 1), fun i j => ?_⟩ hns
      rw [he]
      exact B_two_eq_C_two _ _
    · obtain ⟨y, hy⟩ := B_unit _ (hpos' e) (by omega) (transport_len e he len hlen) (e x₀)
        (transport_max e len x₀ hx₀)
      exact Or.inl ⟨e.symm y, by rw [he, Equiv.apply_symm_apply]; exact hy⟩
  · exact absurd ⟨n, hn, e, he⟩ hns
  · exact Or.inl (simplyLaced_unit hM hI (simplyLaced_of e he D_simplyLaced) x₀ x₁ hx)
  · exact Or.inl (simplyLaced_unit hM hI (simplyLaced_of e he E_simplyLaced) x₀ x₁ hx)
  · exact Or.inl (simplyLaced_unit hM hI (simplyLaced_of e he E_simplyLaced) x₀ x₁ hx)
  · exact Or.inl (simplyLaced_unit hM hI (simplyLaced_of e he E_simplyLaced) x₀ x₁ hx)
  · obtain ⟨y, hy⟩ := F4_unit _ (hpos' e) (transport_len e he len hlen) (e x₀)
      (transport_max e len x₀ hx₀)
    exact Or.inl ⟨e.symm y, by rw [he, Equiv.apply_symm_apply]; exact hy⟩
  · obtain ⟨y, hy1, hy2⟩ := G2_unit _ (hpos' e) (transport_len e he len hlen) (e x₀)
      (transport_max e len x₀ hx₀)
    exact Or.inr ⟨e.symm y, by rw [he, Equiv.apply_symm_apply]; exact hy1,
      by rw [he, Equiv.apply_symm_apply]; exact hy2⟩

end Abstract

end Langlands.LinearAlgebra.FiniteCartanMatrix

namespace Langlands.GroupScheme.SplitPinning

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem finiteCartan_of_equiv'
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Matrix I I ℤ} {N : Matrix J J ℤ}
    (e : I ≃ J) (he : ∀ i j, M i j = N (e i) (e j))
    (hN : N.IsFiniteCartan) : M.IsFiniteCartan := by
  refine ⟨fun i => (he i i).trans (hN.diag _),
    fun i j hij => ?_, fun i j => ?_, ?_⟩
  · rw [he]
    exact hN.offDiag_nonpos _ _ (e.injective.ne hij)
  · rw [he, he]
    exact hN.zero_comm _ _
  · obtain ⟨d, hd, hpos⟩ := hN.exists_posDef
    refine ⟨d ∘ e, fun i => hd (e i), ?_⟩
    convert hpos.submatrix e.injective using 1
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, Function.comp_apply, he]

/-- The based Cartan matrix of a split pinning is a finite-type Cartan matrix. -/
theorem base_cartanMatrix_isFiniteCartan [Fintype p.base.support]
    [DecidableEq p.base.support] : p.base.cartanMatrix.IsFiniteCartan := by
  classical
  let : p.rootDatum.IsReduced := p.isReduced
  let : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  have hfin : (relativeRoots p.inclusion).Finite := by
    have : Finite (relativeRoots p.inclusion) :=
      Finite.of_equiv _ p.isRootDatum.relativeRootEquiv
    exact Set.toFinite _
  let : Finite (relativeRoots p.inclusion) := hfin.to_subtype
  let Q := p.isRootDatum.relativeRootReflectionData.rootPairing p.isSplitTorus hfin
  let : Q.IsRootSystem :=
    p.isRootDatum.relativeRootReflectionData.rootPairing_isRootSystem p.isSplitTorus hfin
  let : Q.IsCrystallographic :=
    p.isRootDatum.relativeRootReflectionData.rootPairing_isCrystallographic p.isSplitTorus hfin
  let bQ := p.isRootDatum.rationalBase p.isSplitTorus hfin p.base
  let e := p.isRootDatum.rationalBaseSupportEquiv p.isSplitTorus hfin p.base
  have he (a c : p.base.support) : p.base.cartanMatrix a c = bQ.cartanMatrix (e a) (e c) :=
    (p.isRootDatum.cartanMatrix_rationalBaseSupportEquiv p.isSplitTorus hfin p.base a c).symm
  exact finiteCartan_of_equiv' e he bQ.cartanMatrix_isFiniteCartan


private theorem pairingIn_eq_pairing'' (i j : p.rootIndex) :
    p.rootDatum.pairingIn ℤ i j = p.rootDatum.pairing i j := by
  simpa only [Algebra.algebraMap_self_apply] using p.rootDatum.algebraMap_pairingIn ℤ i j

private theorem pairing_mul_rootLength (B : p.rootDatum.RootPositiveForm ℤ)
    (i j : p.rootIndex) :
    p.rootDatum.pairing j i * B.rootLength i = p.rootDatum.pairing i j * B.rootLength j := by
  simpa only [pairingIn_eq_pairing'' p] using B.pairingIn_mul_eq_pairingIn_mul_swap i j

private theorem pairing_reflectionPerm_left (i j l : p.rootIndex) :
    p.rootDatum.pairing (p.rootDatum.reflectionPerm i j) l =
      p.rootDatum.pairing j l - p.rootDatum.pairing j i * p.rootDatum.pairing i l := by
  change p.rootDatum.toLinearMap (p.rootDatum.root (p.rootDatum.reflectionPerm i j))
    (p.rootDatum.coroot l) = _
  rw [p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_root]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    RootPairing.root_coroot_eq_pairing, smul_eq_mul]

/-- A simple root satisfying the long-root comparison against every root has maximal root
length. -/
private theorem long_simple_rootLength_eq_max (B : p.rootDatum.RootPositiveForm ℤ)
    (hI : p.base.cartanMatrix.IsIndecomposable)
    (a : p.rootIndex) (ha : ∀ i, B.rootLength i ≤ B.rootLength a)
    (i : p.base.support)
    (hi : ∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs) :
    B.rootLength i = B.rootLength a := by
  let : p.rootDatum.IsReduced := p.isReduced
  let meets (j : p.base.support) :=
    ∃ b, B.rootLength b = B.rootLength a ∧ p.rootDatum.pairing b j ≠ 0
  have hl (j l : p.rootIndex) :
      B.rootLength (p.rootDatum.reflectionPerm j l) = B.rootLength l := by
    rw [← Algebra.algebraMap_self_apply (B.rootLength (p.rootDatum.reflectionPerm j l)),
      B.algebraMap_rootLength, p.rootDatum.root_reflectionPerm,
      (show ∀ x y, B.form (p.rootDatum.reflection j x) (p.rootDatum.reflection j y) = B.form x y
        from B.isOrthogonal_reflection j),
      ← B.algebraMap_rootLength, Algebra.algebraMap_self_apply]
  have hmeet : meets i := by
    by_contra hno
    obtain ⟨j, hj, hja⟩ := p.base.exists_mem_support_pos_pairingIn_ne_zero a
    have hja' : p.rootDatum.pairing j a ≠ 0 := by
      simpa only [pairingIn_eq_pairing'' p] using hja
    have hjm : meets ⟨j, hj⟩ :=
      ⟨a, rfl, fun h => hja' (p.rootDatum.pairing_eq_zero_iff'.mp h)⟩
    obtain ⟨l, j, hlm, hjm, hlj⟩ :=
      Langlands.LinearAlgebra.FiniteCartanMatrix.indecomposable_exists_crossing
        hI meets ⟨j, hj⟩ i hjm hno
    obtain ⟨b, hb, hbj⟩ := hjm
    have hbl : p.rootDatum.pairing b l = 0 := by
      by_contra h
      exact hlm ⟨b, hb, h⟩
    have hrl : p.rootDatum.pairing (p.rootDatum.reflectionPerm j b) l = 0 := by
      by_contra h
      exact hlm ⟨p.rootDatum.reflectionPerm j b, (hl j b).trans hb, h⟩
    rw [pairing_reflectionPerm_left p, hbl, zero_sub, neg_eq_zero, mul_eq_zero] at hrl
    exact hlj (p.base.cartanMatrix_apply_eq_zero_iff_pairing.mpr
      (p.rootDatum.pairing_eq_zero_iff'.mp (hrl.resolve_left hbj)))
  obtain ⟨b, hb, hbi⟩ := hmeet
  have habs := congrArg Int.natAbs (pairing_mul_rootLength p B i b)
  simp only [Int.natAbs_mul] at habs
  have hpos : 0 < (p.rootDatum.pairing i b).natAbs :=
    Int.natAbs_pos.mpr (fun h => hbi (p.rootDatum.pairing_eq_zero_iff'.mp h))
  have hle : (B.rootLength b).natAbs ≤ (B.rootLength i).natAbs := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      _ = (p.rootDatum.pairing b i).natAbs * (B.rootLength i).natAbs := habs.symm
      _ ≤ _ := Nat.mul_le_mul_right _ (hi b)
  have hle' : B.rootLength b ≤ B.rootLength i := by
    rw [← Int.natAbs_of_nonneg (B.rootLength_pos b).le,
      ← Int.natAbs_of_nonneg (B.rootLength_pos i).le]
    exact_mod_cast hle
  exact le_antisymm (ha i) (hb ▸ hle')

open Langlands.LinearAlgebra.FiniteCartanMatrix in
/-- The data used to apply the Cartan classification to the based Cartan matrix: a length
function on the simple roots, maximal at every long simple root. -/
private theorem classification_data (hI : p.base.cartanMatrix.IsIndecomposable)
    [Fintype p.base.support] [DecidableEq p.base.support] [Nonempty p.base.support] :
    p.base.cartanMatrix.IsFiniteCartan ∧ HasIrreducibleCartanType p.base.cartanMatrix ∧
      ∃ len : p.base.support → ℤ, (∀ i, 0 < len i) ∧
        (∀ i j, p.base.cartanMatrix j i * len i = p.base.cartanMatrix i j * len j) ∧
        ∀ i : p.base.support,
          (∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs) →
          ∀ y, len y ≤ len i := by
  classical
  let : p.rootDatum.IsReduced := p.isReduced
  let : Fintype p.rootIndex := Fintype.ofFinite _
  have hM := p.base_cartanMatrix_isFiniteCartan
  refine ⟨hM, Langlands.LinearAlgebra.finiteCartanClassification _ _ hM hI, ?_⟩
  let B := p.rootDatum.posRootForm ℤ
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset p.rootIndex)
    B.rootLength ⟨(Classical.arbitrary p.base.support : p.rootIndex), Finset.mem_univ _⟩
  refine ⟨fun i => B.rootLength i, fun i => B.rootLength_pos _, fun i j => ?_,
    fun i hi y => ?_⟩
  · change p.rootDatum.pairingIn ℤ j i * _ = p.rootDatum.pairingIn ℤ i j * _
    rw [pairingIn_eq_pairing'' p, pairingIn_eq_pairing'' p]
    exact pairing_mul_rootLength p B i j
  · change B.rootLength y ≤ B.rootLength i
    rw [long_simple_rootLength_eq_max p B hI a (fun j => ha j (Finset.mem_univ _)) i hi]
    exact ha y (Finset.mem_univ _)

/-- A property that passes from a simple root `j` to a simple root `i` whenever
`⟨i, j^∨⟩ = ±1` passes between any two long simple roots. -/
theorem long_simple_propagate (hI : p.base.cartanMatrix.IsIndecomposable)
    (α₀ α₁ : p.base.support)
    (hα₀ : ∀ j, (p.rootDatum.pairing j α₀).natAbs ≤ (p.rootDatum.pairing α₀ j).natAbs)
    (hα₁ : ∀ j, (p.rootDatum.pairing j α₁).natAbs ≤ (p.rootDatum.pairing α₁ j).natAbs)
    (Q : p.rootIndex → Prop) (hQ : Q α₀)
    (hstep : ∀ i j : p.base.support, Q j →
      (p.rootDatum.pairing i j = 1 ∨ p.rootDatum.pairing i j = -1) → Q i) :
    Q α₁ := by
  classical
  let : Fintype p.base.support := Fintype.ofFinite _
  let : Nonempty p.base.support := ⟨α₀⟩
  obtain ⟨hM, htype, len, hpos, hlen, hmax⟩ := classification_data p hI
  refine Langlands.LinearAlgebra.FiniteCartanMatrix.maxLength_propagate hI htype len hpos hlen
    (fun i : p.base.support => Q i) α₀ α₁ (hmax α₀ hα₀) (hmax α₁ hα₁) hQ ?_
  intro x y hy hxy
  refine hstep x y hy (Or.inr ?_)
  rw [← pairingIn_eq_pairing'' p]
  exact hxy

/-- If the based Cartan matrix is indecomposable with at least two simple roots and is not a
numbering of `CartanMatrix.C n` with `n ≥ 2`, a long simple root `α` has a root `β` with
`⟨α, β^∨⟩ = ±1`. The rank hypothesis is needed: in type `A₁` the pairings of the simple root
with the coroots are `±2`. -/
theorem exists_unit_pairing_of_long_simple (hI : p.base.cartanMatrix.IsIndecomposable)
    (hcard : 2 ≤ p.base.support.card)
    (hns : ¬ ∃ n : ℕ, 2 ≤ n ∧ Langlands.LinearAlgebra.FiniteCartanMatrix.HasCartanMatrix
      p.base.cartanMatrix (CartanMatrix.C n))
    (α₀ : p.base.support)
    (hα₀ : ∀ j, (p.rootDatum.pairing j α₀).natAbs ≤ (p.rootDatum.pairing α₀ j).natAbs) :
    ∃ β : p.rootIndex, p.rootDatum.pairing α₀ β = 1 ∨ p.rootDatum.pairing α₀ β = -1 := by
  classical
  let : Fintype p.base.support := Fintype.ofFinite _
  let : Nonempty p.base.support := ⟨α₀⟩
  obtain ⟨hM, htype, len, hpos, hlen, hmax⟩ := classification_data p hI
  obtain ⟨x₁, hx₁, hne⟩ : ∃ x ∈ p.base.support, x ≠ (α₀ : p.rootIndex) :=
    Finset.exists_mem_ne (by omega) (α₀ : p.rootIndex)
  rcases Langlands.LinearAlgebra.FiniteCartanMatrix.maxLength_unit hM hI htype hns len hpos
    hlen α₀ ⟨x₁, hx₁⟩ (fun h => hne (congrArg Subtype.val h)) (hmax α₀ hα₀) with
    ⟨y, hy⟩ | ⟨y, hy1, hy2⟩
  · refine ⟨y, Or.inr ?_⟩
    rw [← pairingIn_eq_pairing'' p]
    exact hy
  · refine ⟨p.rootDatum.reflectionPerm y α₀, Or.inr ?_⟩
    have h1 : p.rootDatum.pairing y α₀ = -1 := by rw [← pairingIn_eq_pairing'' p]; exact hy1
    have h2 : p.rootDatum.pairing α₀ y = -3 := by rw [← pairingIn_eq_pairing'' p]; exact hy2
    rw [p.rootDatum.pairing_reflectionPerm, pairing_reflectionPerm_left p,
      p.rootDatum.pairing_same, h1, h2]
    norm_num

end Langlands.GroupScheme.SplitPinning
