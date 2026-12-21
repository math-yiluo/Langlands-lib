import Langlands.Stabilization.Global.HeckeAutomorphic
import Langlands.Stabilization.Global.HeckeLevels

/-! # Spherical multipliers and decompositions by Hecke classes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeSpectrum

variable (U : HeckeSpectrum F G) (D : HeckeData F G)

/-- One local characteristic function away from `S`, including a choice of
transversal for evaluating its convolution action. -/
structure BasisTest (S : Finset (FinitePlace F)) where
  v : FinitePlace F
  outside : v ∉ S
  g : PlaceGroupPoints F G (.inr v)
  reps : Finset (PlaceGroupPoints F G (.inr v))
  transversal : IsDoubleCosetTransversal (U.K v).toSubgroup g reps

/-- Present a spherical test by a finite sum of scalar multiples of products
of local double cosets. The empty product acts as the unit at this level. -/
abbrev SphericalTest (S : Finset (FinitePlace F)) := List (ℂ × List (U.BasisTest S))

variable {U D} {S : Finset (FinitePlace F)}

/-- Left convolution with volume one on the compact subgroup. -/
def BasisTest.apply (h : U.BasisTest S) (f : AdelicGroupPoints F G → ℂ) :
    AdelicGroupPoints F G → ℂ :=
  fun y => ∑ x ∈ h.reps, f ((atOnePlace F G h.v x)⁻¹ * y)

def BasisTest.value (h : U.BasisTest S) (c : U.Family S) : ℂ :=
  U.eval h.v (c.value h.v h.outside) h.g

/-- The multiplier action on tests in the chart `x θ`. -/
def convolve (h : U.SphericalTest S) (f : AdelicGroupPoints F G → ℂ) :
    AdelicGroupPoints F G → ℂ :=
  (h.map fun w => w.1 • w.2.foldr BasisTest.apply f).sum

/-- The unramified character (3.3.2), evaluated on a presentation of a test. -/
def transform (h : U.SphericalTest S) (c : U.Family S) : ℂ :=
  (h.map fun w => w.1 * (w.2.map fun b => b.value c).prod).sum

/-- Forget the level while retaining central compatibility. -/
def classOf (c : U.CAAt D S) : U.CA D := ⟨c.val.toClass, S, c.val, c.property, rfl⟩

/-- The restricted family still has the same central character witness. -/
def restrict {R : Finset (FinitePlace F)} (h : S ⊆ R) (c : U.CAAt D S) : U.CAAt D R := by
  refine ⟨c.val.restrict h, ?_⟩
  obtain ⟨ζ, hζ, he, hc⟩ := c.property
  exact ⟨ζ, hζ, he, hc.mono fun _ e k => e (fun i => k (h i))⟩

/-- The embedding of the level in the full module. -/
def includeLevel (f : D.atLevel U.K S) : D.space := ⟨f.val, f.property.1⟩

variable (U D)

/-- Level summands. The label support is finite for each test. -/
abbrev LevelParts := ∀ S : Finset (FinitePlace F),
  D.atLevel U.K S →ₗ[ℂ] (↥(U.CAAt D S) →₀ ℂ)

/-- Global summands. The label support is finite for each test. -/
abbrev ClassParts := D.space →ₗ[ℂ] (↥(U.CA D) →₀ ℂ)

variable {U D}

/-- At each level above `V`, decomposition into eigenforms (3.3.3) with a
single finite set of labels for each Hecke bound. -/
structure ExpandsAt (V : Finset (FinitePlace F)) (I : D.space →ₗ[ℂ] ℂ)
    (P : U.LevelParts D) : Prop where
  good : U.bad ⊆ V
  total : ∀ S, V ⊆ S → ∀ f : D.atLevel U.K S,
    (P S f).sum (fun _ z => z) = I (includeLevel f)
  bound : ∀ S, V ⊆ S → ∀ b : D.Bound, ∃ C : Finset (U.CAAt D S),
    ∀ f : D.atLevel U.K S, D.HasBound b f.val → (P S f).support ⊆ C
  eigen : ∀ S, V ⊆ S → ∀ (f : D.atLevel U.K S) (h : U.SphericalTest S),
    ∃ g : D.atLevel U.K S, g.val = convolve h f.val ∧
      ∀ c : U.CAAt D S, P S g c = transform h c.val * P S f c

/-- Transition law under enlargement of the excluded set. -/
def Coherent (V : Finset (FinitePlace F)) (P : U.LevelParts D) : Prop :=
  ∀ S R, V ⊆ S → ∀ h : S ⊆ R, ∀ (f : D.atLevel U.K S) (g : D.atLevel U.K R),
    f.val = g.val → Finsupp.mapDomain (restrict (U := U) (D := D) h) (P S f) = P R g

/-- Decomposition (3.3.1) over the enlarged set and regrouping (3.3.4). -/
structure Expands (V : Finset (FinitePlace F)) (I : D.space →ₗ[ℂ] ℂ)
    (P : U.LevelParts D) (A : U.ClassParts D) : Prop where
  total : ∀ f : D.space, (A f).sum (fun _ z => z) = I f
  bound : ∀ b : D.Bound, ∃ C : Finset (U.CA D),
    ∀ f : D.space, D.HasBound b f.val → (A f).support ⊆ C
  group : ∀ S, V ⊆ S → ∀ f : D.atLevel U.K S,
    Finsupp.mapDomain classOf (P S f) = A (includeLevel f)

/-- Automorphic support of the finite-level trace formula. -/
def AutomorphicAt (V : Finset (FinitePlace F)) (M : AutomorphicModel D)
    (P : U.LevelParts D) : Prop :=
  ∀ S, V ⊆ S → ∀ f : D.atLevel U.K S, ∀ c ∈ (P S f).support, c.val ∈ U.CAutAt M S

/-- Extension by zero off the automorphic subset. -/
def AutomorphicSupport (M : AutomorphicModel D) (A : U.ClassParts D) : Prop :=
  ∀ f : D.space, ∀ c ∈ (A f).support, c.val ∈ U.CAut M

end HeckeSpectrum

open HeckeSpectrum

/-- Descend the level expansions to the global module. Uniqueness at any
one common level also applies to comparisons of two different expansions. -/
def HeckeDescentStatement : Prop :=
  HeckeLevelsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (U : HeckeSpectrum F G) (D : HeckeData F G), D.CompatibleLevels U.K →
    ∀ (V : Finset (FinitePlace F)) (I : D.space →ₗ[ℂ] ℂ) (P : U.LevelParts D),
    ExpandsAt V I P →
      Coherent V P ∧
      (∀ (V' : Finset (FinitePlace F)) (Q : U.LevelParts D), ExpandsAt V' I Q →
        ∀ S, V ⊆ S → V' ⊆ S → P S = Q S) ∧
      (∃! A : U.ClassParts D, Expands V I P A) ∧
      (∀ A : U.ClassParts D, Expands V I P A → ∀ M : AutomorphicModel D,
        AutomorphicAt V M P → AutomorphicSupport M A)

end Langlands.Stabilization.Global
