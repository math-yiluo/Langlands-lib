import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantSigns

/-! # Separating finitely many coordinates of the idèle norm quotient -/

noncomputable section
open Langlands.Global
open scoped QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
open Langlands.Stabilization.Elliptic.SL2 (IdeleLabels)
local notation "sgn" => Langlands.Stabilization.Elliptic.SL2.sign

variable {K : Type} [Field K] [NumberField K] {d : K} [Fact (¬ IsSquare d)] {A : Type*}

/-- One non-norm class at each selected place, separated by the component maps. -/
structure Selection (d : K) [Fact (¬ IsSquare d)] (A : Type*) where
  part : A → IdeleLabels d →* IdeleLabels d
  generator : A → IdeleLabels d
  negative : ∀ i, sgn d (generator i) = -1
  detect : ∀ i q, sgn d (part i q) = 1 ↔ part i q = 1
  same : ∀ i, part i (generator i) = generator i
  other : ∀ i j, i ≠ j → part i (generator j) = 1

namespace Selection
variable (P : Selection d A)

/-- Classes trivial at every selected place. -/
def away : Subgroup (IdeleLabels d) := ⨅ i, (P.part i).ker

theorem mem_away (q : IdeleLabels d) : q ∈ P.away ↔ ∀ i, P.part i q = 1 := by
  simp only [away, Subgroup.mem_iInf, MonoidHom.mem_ker]

def bit (q : IdeleLabels d) (i : A) : Bool := by
  classical
  exact if P.part i q = 1 then false else true

theorem sign_bit (q : IdeleLabels d) (i : A) :
    sgn d (P.part i q) = if P.bit q i then -1 else 1 := by
  unfold bit
  split
  · exact (P.detect i q).mpr ‹_›
  · exact (sign_cases d _).resolve_left (mt (P.detect i q).mp ‹_›)

theorem part_eq_iff (q q' : IdeleLabels d) (i : A) :
    P.part i q = P.part i q' ↔ sgn d (P.part i q) = sgn d (P.part i q') := by
  have hn : sgn d (P.part i q') ≠ 0 := by
    rcases sign_cases d (P.part i q') with h | h <;> rw [h] <;> norm_num
  simpa only [map_div, div_eq_one, div_eq_one_iff_eq hn] using (P.detect i (q / q')).symm

variable [Fintype A]

def insert (b : A → Bool) : IdeleLabels d := ∏ i, if b i then P.generator i else 1

theorem part_insert (b : A → Bool) (i : A) :
    P.part i (P.insert b) = if b i then P.generator i else 1 := by
  rw [insert, map_prod, Finset.prod_eq_single i]
  · simp only [apply_ite (P.part i), P.same, map_one]
  · intro j _ hji
    simp only [apply_ite (P.part i), P.other i j (Ne.symm hji), map_one, ite_self]
  · simp

theorem sign_insert (b : A → Bool) :
    sgn d (P.insert b) = ∏ i, if b i then (-1 : ℂ) else 1 := by
  simp only [insert, map_prod, apply_ite (sgn d), P.negative, map_one]

theorem part_insert_bit (q : IdeleLabels d) (i : A) :
    P.part i (P.insert (P.bit q)) = P.part i q := by
  rw [P.part_eq_iff, P.part_insert, apply_ite (sgn d), P.negative, map_one, P.sign_bit q]

/-- Remove exactly the selected components. -/
def remainder (q : IdeleLabels d) : P.away :=
  ⟨q / P.insert (P.bit q), (P.mem_away _).mpr fun i => by
    rw [map_div, P.part_insert_bit, div_self']⟩

theorem bit_mul_insert (x : P.away) (b : A → Bool) : P.bit (x.val * P.insert b) = b := by
  funext i
  have hn : P.generator i ≠ 1 := by
    intro h
    have e := P.negative i
    rw [h, map_one] at e
    norm_num at e
  have he : P.part i (x.val * P.insert b) = if b i then P.generator i else 1 := by
    rw [map_mul, (P.mem_away _).mp x.property i]
    exact (_root_.one_mul (P.part i (P.insert b))).trans (P.part_insert b i)
  cases h : b i
  · exact ite_eq_left (by simpa [h] using he)
  · exact ite_eq_right (by rw [he, h]; exact hn)

/-- Reassemble a determinant class from the complement and the two choices at each place. -/
def assemble : (P.away × (A → Bool)) ≃ IdeleLabels d where
  toFun x := x.1.val * P.insert x.2
  invFun q := (P.remainder q, P.bit q)
  left_inv := by
    rintro ⟨x,b⟩
    refine Prod.ext (Subtype.ext ?_) (P.bit_mul_insert x b)
    change (x.val * P.insert b) / P.insert (P.bit (x.val * P.insert b)) = x.val
    rw [P.bit_mul_insert, mul_div_cancel_right]
  right_inv q := div_mul_cancel q _

theorem sign_assemble (x : P.away) (b : A → Bool) :
    sgn d (P.assemble (x,b)) = sgn d x.val * ∏ i, if b i then (-1 : ℂ) else 1 := by
  change sgn d (x.val * P.insert b) = _
  rw [map_mul, P.sign_insert]

end Selection

section Mixed
variable (d) {I : Type*} (r : I ↪ RealPlace K) (S : Finset (FinitePlace K))
  (u : ∀ v : S, (FiniteCompletion K v.val)ˣ)
  [∀ i, Fact (¬ IsSquare (radicands r d i))]

/-- The selected real places and a finite set of finite places with specified non-norms. -/
def mixed (hu : ∀ v : S, u v ∉ normSubgroup (FiniteSheets.radicand v.val d)) :
    Selection d (I ⊕ S) where
  part := Sum.elim (fun i => infinitePart d (r i).val) (fun v => finitePart d v.val)
  generator := Sum.elim (fun i => infiniteLabel d (r i).val (-1))
    (fun v => finiteLabel d v.val (u v))
  negative := by
    rintro (i|v)
    · exact sign_at_real d r i
    · exact sign_at_finite d v.val (hu v)
  detect := by
    rintro (i|v) q
    · exact sign_infinitePart_one d (r i).val q
    · exact sign_finitePart_one d v.val q
  same := by
    rintro (i|v)
    · simp only [Sum.elim_inl, infiniteLabel, MonoidHom.comp_apply, infinitePart_label,
        IdeleGroup.infinitePlaceIdele_infiniteComponent_same]
    · simp only [Sum.elim_inr, finiteLabel, MonoidHom.comp_apply, finitePart_label,
        IdeleGroup.finitePlaceIdele_finiteComponent_same]
  other := by
    rintro (i|v) (j|w) h
    · have hn : (r i).val ≠ (r j).val := fun e => h (congrArg Sum.inl (r.injective (Subtype.ext e)))
      simp only [Sum.elim_inl, infiniteLabel, MonoidHom.comp_apply, infinitePart_label,
        IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne _ _ _ hn, map_one]
    · simp only [Sum.elim_inl, Sum.elim_inr, finiteLabel, MonoidHom.comp_apply, infinitePart_label,
        IdeleGroup.finitePlaceIdele_infiniteComponent, map_one]
    · simp only [Sum.elim_inl, Sum.elim_inr, infiniteLabel, MonoidHom.comp_apply, finitePart_label,
        IdeleGroup.infinitePlaceIdele_finiteComponent, map_one]
    · have hn : v.val ≠ w.val := fun e => h (congrArg Sum.inr (Subtype.ext e))
      simp only [Sum.elim_inr, finiteLabel, MonoidHom.comp_apply, finitePart_label,
        IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ hn, map_one]

end Mixed
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
