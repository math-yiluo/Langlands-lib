import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.Data.Fintype.Sigma

/-! # The generic coefficient of a sum of intertwined characters

A representation-theoretic step of AGIKMS Appendix D.4, pp. 188–189.
-/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker

universe g x v j i

/-- A finite splitting into admissible irreducible factors, with a separate
index for each copy. No inequivalence between distinct indices is required. -/
structure Splitting {G : Type g} [Group G] [TopologicalSpace G]
    {X : Type x} [AddCommGroup X] [Module ℂ X] (R : Representation ℂ G X) where
  I : Type i
  [finite : Fintype I]
  V : I → Type v
  [add : ∀ a, AddCommGroup (V a)]
  [mod : ∀ a, Module ℂ (V a)]
  rep : ∀ a, Representation ℂ G (V a)
  adm : ∀ a, IsAdmissible (rep a)
  irr : ∀ a, (rep a).IsIrreducible
  inc : ∀ a, (rep a).IntertwiningMap R
  proj : ∀ a, R.IntertwiningMap (rep a)
  retract : ∀ a y, proj a (inc a y) = y
  orthogonal : ∀ a b, a ≠ b → ∀ y, proj a (inc b y) = 0
  total : ∀ y, ∑ a, inc a (proj a y) = y

attribute [instance] Splitting.finite Splitting.add Splitting.mod

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {J : Type j} [Fintype J] {X : J → Type x} [∀ b, AddCommGroup (X b)]
    [∀ b, Module ℂ (X b)] (R : ∀ b, Representation ℂ G (X b))
    (hR : ∀ b, IsAdmissible (R b)) (T : ∀ b, (R b).IntertwiningMap (R b))

/-- Sum over the contributing inducing classes, with the pairing absorbed in `T`.
The integrated action and `T` commute by equivariance. -/
def operatorSum : Distribution G :=
  ∑ b, BaseChange.twistedDistribution μ (R b) (hR b) (T b).toLinearMap

variable {R} (D : ∀ b, Splitting.{g,x,v,i} (R b))

/-- Irreducible occurrences across all inducing representations. -/
abbrev Occ := Σ b, (D b).I

/-- The occurrence has a nonzero functional for the specified subgroup character. -/
def Generic (U : Subgroup G) (χ : U →* ℂˣ) (a : Occ D) : Prop :=
  Nontrivial (functionals U χ ((D a.1).rep a.2))

/-- The ordinary distribution character of one occurrence. -/
def theta (a : Occ D) : Distribution G :=
  Character.distribution μ ((D a.1).rep a.2) ((D a.1).adm a.2)

/-- Scalar diagonal entries of the composite operators on a splitting. -/
def Diagonal (c : Occ D → ℂ) : Prop := ∀ a : Occ D, ∀ y,
  (D a.1).proj a.2 (T a.1 ((D a.1).inc a.2 y)) = c a • y

/-- The weighted operator acts by one on every generic summand. -/
def FixesGeneric (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  ∀ a : Occ D, Generic D U χ a → ∀ y,
    T a.1 ((D a.1).inc a.2 y) = (D a.1).inc a.2 y

end

/-- Conditional extraction from an actual finite admissible splitting after
Whittaker heredity and multiplicity one. The last test is on the group. -/
def GenericCoefficientStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ) {J : Type j} [Fintype J]
    {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    (R : ∀ b, Representation ℂ G (X b)) (hR : ∀ b, IsAdmissible (R b))
    (T : ∀ b, (R b).IntertwiningMap (R b)) (D : ∀ b, Splitting.{g,x,v,i} (R b))
    (b₀ : J), Module.finrank ℂ (functionals U χ (R b₀)) = 1 →
    (∀ b, b ≠ b₀ → ¬ Nontrivial (functionals U χ (R b))) →
    FixesGeneric T D U χ →
    ∃ c : Occ D → ℂ, Diagonal T D c ∧
      (∀ f, operatorSum μ R hR T f = ∑ a, c a * theta μ D a f) ∧
      (∃ a : Occ D, a.1 = b₀ ∧ Generic D U χ a ∧
        (∀ a', Generic D U χ a' → a' = a) ∧ c a = 1) ∧
      (∑ a, if Generic D U χ a then c a else 0) = 1 ∧
      ∃ f : SchwartzBruhat G, f ≠ 0 ∧
        (∀ a, theta μ D a f = if Generic D U χ a then 1 else 0) ∧
        operatorSum μ R hR T f = 1

end Langlands.Endoscopy.Tempered
