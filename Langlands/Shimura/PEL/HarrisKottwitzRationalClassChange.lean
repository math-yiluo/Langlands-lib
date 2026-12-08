import Langlands.Shimura.PEL.HarrisKottwitzFiniteAdelicConjugacy

/-! # Rational conjugacy classes with prescribed real and finite adelic classes -/

noncomputable section

open NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open CentralSimple KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "Gq" => (s).similitudes
local notation "G" => (s).Points ℝ
local notation "Gf" => (s).FiniteAdelicPoints
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal

private abbrev RationalRepresentatives (x : G) (f : Gf) :=
  {γ : Gq // IsConj (atReal γ) x ∧ IsConj (atFinite γ) f}

/-- The rational similitude conjugacy classes in a specified real class and finite adelic class. -/
def RationalClassesAtRealAndFinite (x : G) (f : Gf) : Type :=
  Quotient ((IsConj.setoid Gq).comap (Subtype.val : RationalRepresentatives D x f → Gq))

include C in
private theorem exists_relatedRepresentative
    (hD : D.IsDivision) (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    {x y : G} (h : IsStablyConjugate D x y) {f : Gf} (a : RationalRepresentatives D x f) :
    ∃ b : RationalRepresentatives D y f, D.IsUnitaryConjAtEveryFinitePlace b.val a.val := by
  have hxy : IsStablyConjugate D (atReal a.val) y :=
    (isStablyConjugate_of_isConj D a.property.1).trans h
  obtain ⟨b, _, hreal, hlocal⟩ := D.exists_rationalRepresentative_atInfinity C hD hrep a.val y hxy
  have hstable : IsStablyConjugate D (atReal b) (atReal a.val) :=
    (isStablyConjugate_of_isConj D hreal).trans hxy.symm
  have hadelic := D.isConj_finiteAdelic_of_stableReal_of_localUnitary hD hstable hlocal
  exact ⟨⟨b, hreal, hadelic.trans a.property.2⟩, hlocal⟩

private theorem isConj_of_relatedRepresentative
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    {x : G} {γ γ' η η' : Gq}
    (hr₁ : IsConj (atReal η) x) (hr₂ : IsConj (atReal η') x)
    (hv₁ : D.IsUnitaryConjAtEveryFinitePlace η γ)
    (hv₂ : D.IsUnitaryConjAtEveryFinitePlace η' γ') (h : IsConj γ γ') :
    IsConj η η' := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  have hη : IsConj η (k * η * k⁻¹) := isConj_iff.mpr ⟨k, rfl⟩
  have hv := IsUnitaryConjAtEveryFinitePlace.conj D hv₁ k
  rw [hk] at hv
  have hreal := ((atReal).map_isConj hη).symm.trans (hr₁.trans hr₂.symm)
  exact hη.trans (D.isConj_of_isConj_real_of_unitaryConj_finite C hD hr hreal
    (IsUnitaryConjAtEveryFinitePlace.trans D hv (IsUnitaryConjAtEveryFinitePlace.symm D hv₂)))

/-- Keeping the finite adelic class fixed, two stably conjugate real classes have
equivalent fibers of rational conjugacy classes. The map changes the real
representative while preserving each finite local unitary class. -/
def rationalClassesAtRealAndFiniteEquiv
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    {x y : G} (h : IsStablyConjugate D x y) (f : Gf) :
    D.RationalClassesAtRealAndFinite x f ≃ D.RationalClassesAtRealAndFinite y f := by
  let forward (a : RationalRepresentatives D x f) : RationalRepresentatives D y f :=
    (D.exists_relatedRepresentative C hD hrep h a).choose
  let backward (b : RationalRepresentatives D y f) : RationalRepresentatives D x f :=
    (D.exists_relatedRepresentative C hD hrep h.symm b).choose
  have hf (a : RationalRepresentatives D x f) : D.IsUnitaryConjAtEveryFinitePlace (forward a) a :=
    (D.exists_relatedRepresentative C hD hrep h a).choose_spec
  have hb (b : RationalRepresentatives D y f) : D.IsUnitaryConjAtEveryFinitePlace (backward b) b :=
    (D.exists_relatedRepresentative C hD hrep h.symm b).choose_spec
  refine
    { toFun := Quotient.map forward (fun a b hab =>
        D.isConj_of_relatedRepresentative C hD hr
          (forward a).property.1 (forward b).property.1 (hf a) (hf b) hab)
      invFun := Quotient.map backward (fun a b hab =>
        D.isConj_of_relatedRepresentative C hD hr
          (backward a).property.1 (backward b).property.1 (hb a) (hb b) hab)
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      exact D.isConj_of_isConj_real_of_unitaryConj_finite C hD hr
        ((backward (forward a)).property.1.trans a.property.1.symm)
        (IsUnitaryConjAtEveryFinitePlace.trans D (hb (forward a)) (hf a))
  · intro q
    induction q using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      exact D.isConj_of_isConj_real_of_unitaryConj_finite C hD hr
        ((forward (backward b)).property.1.trans b.property.1.symm)
        (IsUnitaryConjAtEveryFinitePlace.trans D (hf (backward b)) (hb b))

end Langlands.Shimura.CentralSimpleUnitaryData
