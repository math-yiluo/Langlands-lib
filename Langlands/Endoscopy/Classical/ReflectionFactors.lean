import Langlands.Endoscopy.Classical.ReflectionFields
import Langlands.Endoscopy.CoTempered.StarNormalization
import Langlands.Endoscopy.Classical.ReflectionArtin
import Langlands.Endoscopy.GenericIntertwining.ClassicalLine
import Langlands.LocalFactor.CommonClosureSpectralAnalyticProof

/-! # Spectral inputs to the two classical normalizations -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Tower
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open CommonClosureGammaAnalytic NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor Parameter Parameter.LocalKind GenericIntertwining
open CoTempered.MainDiagram

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {k n d r : ℕ} {f : Family}

section Spectral
variable {ψ : AdditiveCharacter F E} (μ : SelfDualMeasure F E ψ) (a : GradedPair.{u,u} F E)

/-- The two regular-at-one requirements of `GradedFactor`. -/
def Regular : Prop :=
  pairDenominator F E a.pair (parameterFrobenius F E) 1 ≠ 0 ∧
    pairDenominator F E a.pair.dual (parameterFrobenius F E) 1 ≠ 0

def epsilon : SpectralEpsilon where
  val := let z := normalizedSystem.{u,u} F
         GradedPair.epsilon F E z.val.1 z.val.2 z.property ψ μ (parameterFrobenius F E) a
  entire := by
    intro s
    let z := normalizedSystem.{u,u} F
    exact (conditionalEpsilonValue_analyticAt F z.val.1 z.val.2 z.property E ψ μ.val a.pair a.cont
      (parameterFrobenius F E) s (commonClosureSpectralAnalytic F _ _ _ _ _ _ _ _)).differentiableAt

def euler (A : Pair.{u,u} F E) (h : pairDenominator F E A (parameterFrobenius F E) 1 ≠ 0) :
    RegularL where
  L := ⟨pairDenominator F E A (parameterFrobenius F E),
    fun s => (analyticAt_spectralDenominator _ _ _ s).differentiableAt, ⟨1,h⟩⟩
  regular := h

def factor (h : Regular a) : GradedFactor := ⟨euler a.pair h.1, euler a.pair.dual h.2, epsilon μ a⟩

def gamma (s : ℂ) :=
  let z := normalizedSystem.{u,u} F
  GradedPair.gamma F E z.val.1 z.val.2 z.property ψ μ (parameterFrobenius F E) a s

def modified (s : ℂ) :=
  let z := normalizedSystem.{u,u} F
  modifiedGamma F E z.val.1 z.val.2 z.property ψ μ.val a.pair a.cont (parameterFrobenius F E)
    (a.weight * s)

theorem factor_gamma (h : Regular a) (s : ℂ) :
    (factor μ a h).gamma (a.weight*s) = gamma μ a s := rfl

theorem factor_inverse (h : Regular a) (s : ℂ) :
    (factor μ a h).inverseArthur (a.weight*s) = (modified μ a s)⁻¹ := by
  let D := pairDenominator F E a.pair (parameterFrobenius F E)
  let e := ((epsilon μ a).val (a.weight*s) : ℂ)
  change D (1+a.weight*s) / (e * D (a.weight*s)) =
    (e * (D (1+a.weight*s))⁻¹ / (D (a.weight*s))⁻¹)⁻¹
  simp only [div_eq_mul_inv, inv_inv, mul_inv_rev]
  ac_rfl

end Spectral

variable {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
  (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ))
  (D : Splitting f ψ) (S : Set (Internal f k r))
  (X : LRep nonarchimedean (weilSubgroup F E) k)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)
  (R : LRep nonarchimedean (base F) d)

def second : GradedPair.{u,u} F (baseExtension F) where
  weight := 2
  positive := by decide
  pair := artinFactorPair F _ R
  cont := artinFactorPair_continuous F _ R

theorem modified_second (s : ℂ) :
    modified μ (second R) s = normalizedGamma.{u,u} F (baseExtension F) R ψ μ.val (2*s) := by
  change normalizedGamma.{u,u} F (baseExtension F) R ψ μ.val ((↑(2 : ℕ) : ℂ)*s) = _
  rw [Nat.cast_ofNat]

/-- The GL extension and the field of the root diagram can differ in type D. -/
def maximal (h : Regular (grade X Y)) (h' : Regular (second R)) : ClassicalMaximal where
  tensor := factor ν (grade X Y) h
  second := factor μ (second R) h'
  k := k
  n₀ := n
  extension := fieldLambda μ ν
  weyl := weylLambda μ (D.fields μ S)

variable (h : Regular (grade X Y)) (h' : Regular (second R))

theorem induction_constant :
    (maximal μ ν D S X Y R h h').lambda₀ =
      fieldLambda μ ν ^ GradedPair.dimension F E (grade X Y) := by
  rw [dimension]; rfl

theorem classical_coefficient (v : ℂ) (hv : v ≠ 0) (z : ℂ) :
    ((maximal μ ν D S X Y R h h').step v hv).coefficient z =
      ((fieldLambda μ ν ^ (k*n) / fieldLambda μ D.field.measure ^ exponent f k r : ℂˣ) : ℂ) *
        gamma ν (grade X Y) (v*z) * gamma μ (second R) (v*z) := by
  rw [ClassicalMaximal.coefficient, ← factor_gamma ν _ h, ← factor_gamma μ _ h']
  simp only [maximal, ClassicalMaximal.lambda₀, Splitting.weylLambda_count, grade, second,
    Nat.cast_one, Nat.cast_ofNat, one_mul]

theorem classical_normalizer (v : ℂ) (hv : v ≠ 0) (z : ℂ) :
    ((maximal μ ν D S X Y R h h').step v hv).normalizer z =
      ((fieldLambda μ D.field.measure ^ exponent f k r / fieldLambda μ ν ^ (k*n) : ℂˣ) : ℂ) *
        (modified ν (grade X Y) (v*z))⁻¹ *
        (normalizedGamma.{u,u} F (baseExtension F) R ψ μ.val (2*(v*z)))⁻¹ := by
  rw [ClassicalMaximal.normalizer, ← modified_second, ← factor_inverse ν _ h, ← factor_inverse μ _ h']
  simp only [maximal, ClassicalMaximal.lambda₀, Splitting.weylLambda_count, grade, second,
    Nat.cast_one, Nat.cast_ofNat, one_mul]

/-- Fill the single-block entries of a signed table without altering its pair entries. -/
def table {b : ℕ} (T : ClassicalTable b) (M : Fin b → ClassicalMaximal)
    (n : ℕ) (c : ℂˣ) : ClassicalTable b :=
  { T with
    tensor := fun i => if i.2 then (M i.1).tensor.dual else (M i.1).tensor.L
    second := fun i => if i.2 then (M i.1).second.dual else (M i.1).second.L
    tensorEps := fun i => (M i).tensor.eps
    secondEps := fun i => (M i).second.eps
    rank := fun i => (M i).k
    n₀ := n
    extension := c
    weyl := fun i => (M i).weyl }

theorem line_step {b : ℕ} (T : ClassicalTable b) (M : Fin b → ClassicalMaximal)
    (c : ℂˣ) (hn : ∀ i, (M i).n₀ = n) (hc : ∀ i, (M i).extension = c)
    (v : ClassicalTable.Direction b) (i : Fin b) :
    (table T M n c).step v (.inr i) = (M i).step (v.val i) (v.ne i) := by
  change ((table T M n c).maximal i).step _ _ = _
  have he : (table T M n c).maximal i = M i := by
    unfold ClassicalTable.maximal table
    dsimp only
    rw [← hn i, ← hc i]
    rfl
  rw [he]

variable (A : ARep nonarchimedean (weilSubgroup F E) k)

theorem mixedPair_eq : mixedPair A Y = associatedGrade A Y := rfl

theorem inducedMixed_eq (s : ℂ) :
    inducedMixed μ A Y s = modified μ (inducedGrade (associatedArtinRep A) Y) s := rfl

theorem diagram_multiplier (s : ℂ) :
    gradedMultiplier μ A Y R (D.fields μ S) s =
      (((fieldLambda μ D.field.measure ^ exponent f k r : ℂˣ) : ℂ) *
        (modified μ (inducedGrade (associatedArtinRep A) Y) s * modified μ (second R) s)⁻¹)⁻¹ := by
  unfold gradedMultiplier
  rw [Splitting.weylLambda_count, inducedMixed_eq, modified_second]

/-- Select the inducing field separately from the diagram field. -/
def inducing (D : Splitting f ψ) : RootField ψ := if f.unitary then D.field else baseRoot μ

theorem inducing_lambda :
    fieldLambda μ (inducing μ D).measure = if f.unitary then fieldLambda μ D.field.measure else 1 := by
  cases f <;> first | rfl | exact fieldLambda_base μ

/-- Specialization to the ranks and inducing field of the classical group. -/
def sourceMaximal (B : LRep nonarchimedean (weilSubgroup F (inducing μ D).K) k)
    (C : LRep nonarchimedean (weilSubgroup F (inducing μ D).K) (f.residual r))
    (hb : Regular (grade B C)) (hc : Regular (second R)) : ClassicalMaximal :=
  maximal μ (inducing μ D).measure D S B C R hb hc

theorem source_constants (B : LRep nonarchimedean (weilSubgroup F (inducing μ D).K) k)
    (C : LRep nonarchimedean (weilSubgroup F (inducing μ D).K) (f.residual r))
    (hb : Regular (grade B C)) (hc : Regular (second R)) :
    let M := sourceMaximal μ D S R B C hb hc
    M.lambda₀ = (if f.unitary then fieldLambda μ D.field.measure else 1) ^ (k*f.residual r) ∧
      M.weyl = fieldLambda μ D.field.measure ^ exponent f k r := by
  dsimp only [sourceMaximal, ClassicalMaximal.lambda₀, maximal]
  rw [inducing_lambda, Splitting.weylLambda_count]
  exact ⟨rfl,rfl⟩

open CoTempered

theorem star_diagram (U : StarFactors.{u}) (μ : SelfDualMeasure U.F (baseExtension U.F) U.ψF)
    (D : Splitting f U.ψF) (S T : Set (Internal f (U.h.val*U.a.val*U.b.val) r))
    (R : LRep nonarchimedean (base U.F) d) (s : ℂ) :
    let c := (fieldLambda μ D.field.measure ^ exponent f (U.h.val*U.a.val*U.b.val) r : ℂˣ)
    let pure := modified μ (second R) s
    let mixed₀ := fun Y : LRep nonarchimedean (weilSubgroup U.F U.E) U.n =>
      modified μ (inducedGrade (associatedArtinRep U.gl) Y) s
    U.maximalMultiplier μ R (D.fields μ S) s =
      ((c : ℂ) * (mixed₀ (associatedArtinRep U.ψ₀) * pure)⁻¹)⁻¹ ∧
    U.refinedMultiplier μ R (D.fields μ T) s =
      ((c : ℂ) * (mixed₀ U.φπ₀ * pure)⁻¹)⁻¹ :=
  ⟨diagram_multiplier μ D S _ _ _ s, diagram_multiplier μ D T _ _ _ s⟩

end Langlands.Endoscopy.ClassicalReflection.Tower
