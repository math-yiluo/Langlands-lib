import Langlands.Endoscopy.Weighted.InversionIntegral
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The two regular sums for inversion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Inversion
open MeasureTheory QuotientIntegration

universe u

theorem geometric (E : Type u) [Field E] [IsAlgClosed E] (x y : Eˣ) :
    (twist E).IsConjugate ⊤ x y := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((x / y : Eˣ) : E) zero_lt_two
  have h : a ≠ 0 := fun eq => (x / y).ne_zero (by rw [← ha, eq]; simp)
  let b := Units.mk0 a h
  have hb : b ^ 2 = x / y := Units.ext (by simpa [b] using ha)
  exact ⟨b, trivial, by rw [conj, hb, div_div_cancel]⟩

private theorem index : centerIndex (⊤ : Subgroup ℂˣ) ⊥ = 1 :=
  Subgroup.relIndex_eq_one.mpr bot_le

def lifts : EndoscopicLifts ℂˣ where
  s := 1
  fixedG := rootsOfUnity 2 ℂ
  fixedM := rootsOfUnity 2 ℂ
  fixed_le := le_rfl
  G := ⊤
  M := ⊤
  G_le_M := le_rfl
  fixedG_le := le_top
  fixedM_le := le_top
  M' := ⊥
  levi_elliptic := index ▸ one_ne_zero
  induced _ := ⊥

def base : lifts.inducedElliptic := lifts.base (by exact index.trans_ne one_ne_zero)

theorem unique_lift (q : lifts.inducedElliptic) : q = base := by
  apply Subtype.ext
  apply Subtype.ext
  obtain ⟨z, hz⟩ := q.val.property
  rw [← hz, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr
    (show z.val ∈ lifts.fixedG from z.property), mul_one]
  rfl

instance : Unique lifts.inducedElliptic := ⟨⟨base⟩, unique_lift⟩

theorem coefficient (q : lifts.inducedElliptic) : lifts.coefficient q = 1 := by
  change (centerIndex (⊤ : Subgroup ℂˣ) ⊥ : ℚ) / (centerIndex (⊤ : Subgroup ℂˣ) ⊥ : ℚ) = 1
  simp [index]

/-- The unit of the trivial endoscopic group integrated on its one-point quotient. -/
def stableUnit : ℂ :=
  ∫ x : Unit, Set.univ.indicator (fun _ => (1 : ℂ)) x ∂Measure.dirac ()

theorem stableUnit_eq : stableUnit = 1 := by simp [stableUnit]

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

structure NormalizedFactor where
  value : Classes F → ℂˣ
  at_unit : ∀ r ∈ (unitClass F).range, value r = 1

def trivialFactor : NormalizedFactor F where
  value _ := 1
  at_unit _ _ := rfl

variable [CharZero F]

@[instance_reducible] def classFintype
    (hp : 2 < ringChar (LocalField.ResidueField F)) : Fintype (Classes F) :=
  let _ : Finite (Classes F) := Nat.finite_of_card_ne_zero (by rw [card_classes F hp]; decide)
  Fintype.ofFinite _

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]
  [MeasurableSpace (LeftQuotient (⊥ : Subgroup Fˣ))]
  [BorelSpace (LeftQuotient (⊥ : Subgroup Fˣ))]

def summands (D : Representatives F) (Δ : NormalizedFactor F) :
    RegularSummands lifts (twist F) ⊤ Set.univ (Classes F) where
  δ := D.δ
  reps := D.matching
  connected _ := ⊥
  le_full _ := bot_le
  finiteIndex r := by rw [component]; decide
  factor r := Δ.value r
  factor_ne r := (Δ.value r).ne_zero
  integral r := orbital F (D.δ r)
  stable _ := stableUnit

end Langlands.Endoscopy.Weighted.Inversion
