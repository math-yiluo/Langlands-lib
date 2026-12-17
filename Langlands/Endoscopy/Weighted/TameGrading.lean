import Langlands.Endoscopy.Weighted.FieldComparison
import Langlands.Endoscopy.Weighted.ToralLabel
import Langlands.LocalField.AlgebraicExtensionValuation

/-! # Rational valuation and leading terms on the framed tame field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing

universe u v

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

/-- Denominator as an index in the chosen system of tame roots. -/
def tameDen (r : ℚ) (hr : ¬ ringChar k ∣ r.den) : TameIndex (ringChar k) :=
  ⟨r.den, r.den_pos, hr⟩

/-- For `r = n/e` in lowest terms, this is the `n`-th power of the
chosen `e`-th root of the uniformizer, including negative `n`. -/
def TameFrame.power (B : TameFrame A) (r : ℚ) (hr : ¬ ringChar k ∣ r.den) :
    SeparableClosure F :=
  B.root (tameDen r hr) ^ r.num

theorem TameFrame.power_mem (B : TameFrame A) (r : ℚ) (hr : ¬ ringChar k ∣ r.den) :
    B.power r hr ∈ B.tameField := by
  unfold power
  apply zpow_mem
  exact (le_sup_right : IntermediateField.adjoin F (Set.range B.root) ≤ B.tameField)
    (IntermediateField.subset_adjoin F _ ⟨_, rfl⟩)

/-- The actual spectral valuation with the base-field normalization, recorded
in rational coordinates together with the leading coefficient reductions. -/
structure TameGrading (B : TameFrame A) where
  graded : GradedField B.tameField (AlgebraicClosure k)
  val_eq : ∀ x : B.tameField, WithTop.map (fun t : ℚ => (t : ℝ)) (graded.val x) =
    LocalField.algebraicExtensionAddValuation F (SeparableClosure F) x.val
  reduce_eq : ∀ (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (x : graded.piece r),
    ∃ hx : x.val.val / B.power r hr ∈ sepClosureIntegers F,
      residue (sepClosureIntegers F) ⟨x.val.val / B.power r hr, hx⟩ =
        fixedFieldResidueInclusion F (B.residue.symm (graded.reduce r x))
  teich : AlgebraicClosure k → fixedFieldIntegers F
  residue_teich : ∀ z, B.residue (residue (fixedFieldIntegers F) (teich z)) = z
  teich_zero : teich 0 = 0
  teich_order : ∀ z ≠ 0, ∃ m : ℕ, 0 < m ∧ teich z ^ (Nat.card k ^ m - 1) = 1
  lift_mem : ∀ (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k),
    ∃ x : graded.piece r,
      x.val.val = B.power r hr * fixedFieldToSepClosure F (teich z).val ∧ graded.reduce r x = z

namespace TameGrading

variable {B : TameFrame A} (P Q : TameGrading B)

theorem val_unique (x : B.tameField) : P.graded.val x = Q.graded.val x :=
  WithTop.map_injective (Rat.cast_injective (α := ℝ)) ((P.val_eq x).trans (Q.val_eq x).symm)

theorem piece_unique (r : ℚ) : P.graded.piece r = Q.graded.piece r := by
  ext x
  rw [P.graded.mem_piece, Q.graded.mem_piece, P.val_unique Q]

theorem reduce_unique (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (x : B.tameField)
    (h : x ∈ P.graded.piece r) (h' : x ∈ Q.graded.piece r) :
    P.graded.reduce r ⟨x, h⟩ = Q.graded.reduce r ⟨x, h'⟩ := by
  obtain ⟨_, hp⟩ := P.reduce_eq r hr ⟨x, h⟩
  obtain ⟨_, hq⟩ := Q.reduce_eq r hr ⟨x, h'⟩
  exact B.residue.symm.injective ((fixedFieldResidueInclusion F).injective (hp.symm.trans hq))

/-- A section of the graded reduction as a map of sets. -/
def sectionAt (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k) :
    P.graded.piece r :=
  (P.lift_mem r hr z).choose

theorem sectionAt_val (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k) :
    (P.sectionAt r hr z).val.val = B.power r hr * fixedFieldToSepClosure F (P.teich z).val :=
  (P.lift_mem r hr z).choose_spec.1

@[simp] theorem reduce_sectionAt (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k) :
    P.graded.reduce r (P.sectionAt r hr z) = z :=
  (P.lift_mem r hr z).choose_spec.2

theorem reduce_surjective (r : ℚ) (hr : ¬ ringChar k ∣ r.den) :
    Function.Surjective (P.graded.reduce r) :=
  fun z => ⟨P.sectionAt r hr z, P.reduce_sectionAt r hr z⟩

end TameGrading

/-- The chosen roots and residue coordinates give a graded field with the
specified valuation, reductions and multiplicative representatives. -/
def TameGradingStatement : Prop :=
  ∀ {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A), Nonempty (TameGrading B)

end Langlands.Endoscopy.Weighted
