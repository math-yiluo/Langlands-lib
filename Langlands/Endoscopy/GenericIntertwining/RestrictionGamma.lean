import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsStatement
import Langlands.Endoscopy.GenericIntertwining.ConjugateLambda
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient

/-! # The character in the gamma product for restriction of scalars -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open LocalFactor.CommonClosureSpectral LocalFactor.CommonClosureGammaAnalytic
open LocalFactor.NonabelianSystem VirtualRepresentation
open scoped Topology

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- A constituent of the adjoint action, after composition with a parameter.
Its grading is the positive multiplier of the spectral variable. -/
structure GradedPair (L : Extension F) where
  weight : ℕ
  positive : 0 < weight
  pair : Pair.{u,v} F L
  cont : pair.toFiniteRepresentation.IsContinuous

namespace GradedPair

variable (E L : Extension F) (h : E.field ≤ L.field)

def dimension (a : GradedPair.{u,v} F L) : ℕ := a.pair.toFiniteRepresentation.rank

/-- Induce the pair without changing the grade. -/
def induced (a : GradedPair.{u,v} F L) : GradedPair.{u,v} F E where
  weight := a.weight
  positive := a.positive
  pair := inducedPair F E L h a.pair
  cont := (inducedRepresentation F E L h ⟨a.pair.toFiniteRepresentation, a.cont⟩).property

theorem induced_class (a : GradedPair.{u,v} F L) :
    underlyingClass F E (induced F E L h a).pair (induced F E L h a).cont =
      induce F E L h (underlyingClass F L a.pair a.cont) :=
  (induce_ofRepresentation F E L h ⟨a.pair.toFiniteRepresentation, a.cont⟩).symm

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
  (ν : SelfDualMeasure F L (traceCharacter F E L h ψ))
  (Φ : GeometricFrobenius F E) (Ψ : GeometricFrobenius F L)

/-- The complete WD epsilon, with the invariant-quotient correction. -/
def epsilon (a : GradedPair.{u,v} F E) (s : ℂ) : ℂˣ :=
  conditionalEpsilonValue F e ε hε E ψ μ.val a.pair a.cont Φ s

/-- The actual gamma representative at the graded argument. -/
def gamma (a : GradedPair.{u,v} F E) (s : ℂ) : ℂ :=
  gammaExpression F e ε hε E ψ μ.val a.pair a.cont Φ (a.weight * s)

variable (hc : Inductive.SystemInductionCorrectionStatement.{u,v} F)
    (ht : InducedPairFactors.{u,v})

include hc ht in
theorem epsilon_induced (a : GradedPair.{u,v} F L) (s : ℂ) :
    epsilon F E e ε hε ψ μ Φ (induced F E L h a) s =
      extensionLambda F e ε hε E L h ψ μ ν ^ dimension F L a *
        epsilon F L e ε hε (traceCharacter F E L h ψ) ν Ψ a s := by
  have he := extensionLambda.induce_value F e ε hε E L h ψ μ ν hc
    (underlyingClass F L a.pair a.cont) s
  have hd : degree F L (underlyingClass F L a.pair a.cont) = (dimension F L a : ℤ) :=
    ExactGrothendieckGroup.degree_ofRepresentation _ _
  rw [conditionalLanglandsValue_eq, conditionalLanglandsValue_eq, hd, zpow_natCast] at he
  have hq : quotientValue F E (induced F E L h a).pair Φ s = quotientValue F L a.pair Ψ s :=
    (ht F E L h a.pair a.cont Φ Ψ s).2.2
  unfold epsilon conditionalEpsilonValue
  rw [induced_class, he, hq, mul_assoc]

theorem gamma_eq (a : GradedPair.{u,v} F E) (s : ℂ) :
    gamma F E e ε hε ψ μ Φ a s =
    (epsilon F E e ε hε ψ μ Φ a (a.weight * s) : ℂ) *
      pairDenominator F E a.pair Φ (a.weight * s) /
      pairDenominator F E (WeilDeligneRepresentation.dual a.pair) Φ (1 - a.weight * s) := by
  rfl

include hc ht in
theorem gamma_induced (a : GradedPair.{u,v} F L) (s : ℂ) :
    gamma F E e ε hε ψ μ Φ (induced F E L h a) s =
      (extensionLambda F e ε hε E L h ψ μ ν : ℂ) ^ dimension F L a *
        gamma F L e ε hε (traceCharacter F E L h ψ) ν Ψ a s := by
  let t := (a.weight : ℂ) * s
  have hw : (induced F E L h a).weight = a.weight := rfl
  have hp : (induced F E L h a).pair = inducedPair F E L h a.pair := rfl
  rw [gamma_eq, gamma_eq, hw, hp, epsilon_induced F E L h e ε hε ψ μ ν Φ Ψ hc ht,
    (ht F E L h a.pair a.cont Φ Ψ t).1, (ht F E L h a.pair a.cont Φ Ψ (1 - t)).2.1,
    Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc, mul_div_assoc]

/-- Sum of the dimensions over the extension field, with no grade multiplicity. -/
def total (l : List (GradedPair.{u,v} F L)) : ℕ := (l.map (dimension F L)).sum

/-- Product of graded gamma representatives. -/
def product (l : List (GradedPair.{u,v} F E)) (s : ℂ) : ℂ :=
  (l.map (fun a => gamma F E e ε hε ψ μ Φ a s)).prod

include hc ht in
theorem product_induced (l : List (GradedPair.{u,v} F L)) (s : ℂ) :
    product F E e ε hε ψ μ Φ (l.map (induced F E L h)) s =
      (extensionLambda F e ε hε E L h ψ μ ν : ℂ) ^ total F L l *
        product F L e ε hε (traceCharacter F E L h ψ) ν Ψ l s := by
  induction l with
  | nil => simp [total, product]
  | cons a l ih =>
    simp only [product, total, List.map_cons, List.prod_cons, List.sum_cons, pow_add] at ih ⊢
    rw [gamma_induced F E L h e ε hε ψ μ ν Φ Ψ hc ht, ih, mul_mul_mul_comm]

/-- For the Shahidi representative, use the conjugate character throughout
the gamma product. The argument `c` selects the extension constant. -/
def restriction (c : ℂˣ) (l : List (GradedPair.{u,v} F L)) (s : ℂ) : ℂ :=
  ((c : ℂ) ^ total F L l)⁻¹ *
    product F E e ε hε (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ) Φ
      (l.map (induced F E L h)) s

include hc ht in
/-- The corrected (S1′) scalar reduces to the split gamma product upstairs. -/
theorem corrected (l : List (GradedPair.{u,v} F L)) :
    restriction F E L h e ε hε ψ μ Φ
      (extensionLambda F e ε hε E L h (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ)
        (oppositeTraceMeasure F E L h ψ ν)) l =
    product F L e ε hε (traceCharacter F E L h (oppositeCharacter F E ψ))
      (oppositeTraceMeasure F E L h ψ ν) Ψ l := by
  funext s
  unfold restriction
  rw [product_induced F E L h e ε hε _ _ (oppositeTraceMeasure F E L h ψ ν) Φ Ψ hc ht,
    inv_mul_cancel_left₀ (pow_ne_zero _ (Units.ne_zero _))]

/-- Determinant of the permutation representation on embeddings, evaluated
at a Weil lift of minus one. -/
def sign (w : weilSubgroup F E) : ℂˣ :=
  ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
    (induce F E L h (trivialLine.{u,v} F L)) w

include hc in
/-- Changing just the extension constant from the conjugate character to
the original character multiplies the scalar by the graded discrepancy. -/
theorem discrepancy (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1)
    (l : List (GradedPair.{u,v} F L)) (s : ℂ) :
    restriction F E L h e ε hε ψ μ Φ (extensionLambda F e ε hε E L h ψ μ ν) l s =
      (sign.{u,v} F E L h w : ℂ) ^ total F L l *
        restriction F E L h e ε hε ψ μ Φ
          (extensionLambda F e ε hε E L h (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ)
            (oppositeTraceMeasure F E L h ψ ν)) l s := by
  unfold restriction sign
  rw [extensionLambda.opposite F e ε hε E L h ψ μ ν hc w hw, Units.val_mul,
    mul_pow, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _)), one_mul]

include hc ht in
/-- If the split comparison is known on one nonvanishing test, the mixed
character formula is valid there exactly when the discrepancy is trivial. -/
theorem mixed_iff (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1)
    (l : List (GradedPair.{u,v} F L)) {A B : ℂ → ℂ} {s : ℂ}
    (hA : ∀ᶠ z in 𝓝[≠] s, A z ≠ 0)
    (hsplit : LocalCoefficientGerm (product F L e ε hε
      (traceCharacter F E L h (oppositeCharacter F E ψ)) (oppositeTraceMeasure F E L h ψ ν)
      Ψ l) A B s) :
    LocalCoefficientGerm (restriction F E L h e ε hε ψ μ Φ
      (extensionLambda F e ε hε E L h ψ μ ν) l) A B s ↔
      (sign.{u,v} F E L h w : ℂ) ^ total F L l = 1 := by
  rw [← corrected F E L h e ε hε ψ μ ν Φ Ψ hc ht l] at hsplit
  constructor
  · intro hm
    obtain ⟨z, hz, hz', hn⟩ := (hm.and (hsplit.and hA)).exists
    unfold LocalCoefficientAt at hz hz'
    rw [discrepancy F E L h e ε hε ψ μ ν Φ hc w hw, mul_assoc, hz'] at hz
    exact mul_right_cancel₀ hn (hz.trans (one_mul _).symm)
  · intro hu
    filter_upwards [hsplit] with z hz
    rw [discrepancy F E L h e ε hε ψ μ ν Φ hc w hw, hu, one_mul]
    exact hz

end GradedPair

end Langlands.Endoscopy.GenericIntertwining
