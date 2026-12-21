import Langlands.Stabilization.Global.SupplementaryTraces

/-! # Nonnegative sums of characters on compatible families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.Global

universe u i r k z x

namespace PositiveCharacters

/-- A finite linear combination of compatible tests. -/
structure Probe (X : Type x) where
  size : ℕ
  test : Fin size → X
  coeff : Fin size → ℂ

def Probe.eval {X : Type x} (p : Probe X) (φ : X → ℂ) : ℂ :=
  ∑ b, p.coeff b * φ (p.test b)

/-- A finite block for the leading rows of the character expansion. Repeated
sources account for several contributions from the same representation. -/
structure OrbitBlock {X : Type x} {I : Type k} (V : Type) (χ : I → X → ℂ) (c : I → ℝ) where
  indices : Finset I
  S : Finset V
  Rank : Type
  [order : PartialOrder Rank]
  weight : I → S → Rank
  probe : I → Probe X
  outside : ∀ i ∈ indices, ∀ l ∉ indices, (probe i).eval (fun f => c l * χ l f) = 0
  terms : I → Finset ℕ
  source : ℕ → I
  n : ℕ → S → ℂ
  mult : ℕ → ℝ
  entries : ∀ i ∈ indices, ∀ l ∈ indices, (probe i).eval (χ l) =
    ∑ b ∈ terms i, if source b = l then (∏ q, n b q) * mult b else 0
  positive : ∀ i ∈ indices, ∀ b ∈ terms i, source b ∈ indices ∧ 0 < mult b
  diagonal : ∀ i ∈ indices, ∃ b ∈ terms i, source b = i ∧ ∀ q, n b q ≠ 0
  triangular : ∀ i ∈ indices, ∀ b ∈ terms i, ∀ q, n b q ≠ 0 →
    weight i q ≤ weight (source b) q ∧ (weight i q = weight (source b) q → 0 < n b q)

end PositiveCharacters

namespace FamilySystem
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}

/-- An indexed nonnegative combination of irreducible characters. There is
no distinguished member, and repetitions are allowed. -/
structure PositiveExpansion (A : FamilySystem.{u,i,r} D L a) where
  volume : ∀ e, HaarData (AdelicGroupPoints F (A.group e))
  I : Type k
  coord : I → A.E
  rep : ∀ l : I, TestAction.{z} (volume (coord l)) ((A.H (coord l)).symmetric (A.σ (coord l)))
  irreducible : ∀ l, IsTopologicallyIrreducible (rep l).π
  c : I → ℝ
  nonneg : ∀ l, 0 ≤ c l

namespace PositiveExpansion
variable {A : FamilySystem.{u,i,r} D L a} (E : A.PositiveExpansion)

def character (l : E.I) (X : A.Fam) : ℂ :=
  operatorTrace ((E.rep l).act (A.member (E.coord l) X))

def term (l : E.I) (X : A.Fam) : ℂ := E.c l * E.character l X

/-- Only the evaluated, weighted terms have to be finitely supported for a
given Hecke type. The exceptional set is uniform on the whole bound. -/
def Bounded : Prop :=
  ∀ b : A.FamilyBound, ∃ U : Finset E.I, ∀ X, b.Contains X → ∀ l ∉ U, E.term l X = 0

/-- The inner sum at one endoscopic datum. -/
def piece (e : A.E) (X : A.Fam) : ℂ := ∑' l, if E.coord l = e then E.term l X else 0

abbrev OrbitBlock := PositiveCharacters.OrbitBlock (Place F) E.character E.c

def Isolates : Prop := ∀ l : E.I, ∃ R : E.OrbitBlock, l ∈ R.indices

end PositiveExpansion
end FamilySystem

/-- The leading-row argument on a finite block, with arbitrary test space
and pointwise finite support of the evaluated terms. -/
def PositiveCharacters.BlockVanishing : Prop :=
  ∀ {X : Type x} {I : Type k} {V : Type} (χ : I → X → ℂ) (c : I → ℝ),
    (∀ l, 0 ≤ c l) → (∀ f, (Function.support fun l => (c l : ℂ) * χ l f).Finite) →
    (∀ f, ∑' l, (c l : ℂ) * χ l f = 0) →
    ∀ R : PositiveCharacters.OrbitBlock V χ c, ∀ l ∈ R.indices, c l = 0

/-- Global coefficient vanishing on compatible families. Both orders of
summation are justified before assuming the vanishing identity. -/
def HeckePositiveStatement : Prop :=
  LeadingOrbitSumsStatement.{k,k,0,0,0} →
  PositiveCharacters.BlockVanishing.{k,i} ∧
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    (A : FamilySystem.{u,i,r} D L a) (E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A),
    E.Bounded →
    (∀ X : A.Fam, (Function.support fun l => E.term l X).Finite ∧
      (Function.support fun e => E.piece e X).Finite ∧
      (∀ e, A.member e X = 0 → E.piece e X = 0) ∧
      HasSum (fun e => E.piece e X) (∑' l, E.term l X)) ∧
    (E.Isolates → (∀ X, ∑' e, E.piece e X = 0) → ∀ l, E.c l = 0)

end Langlands.Stabilization.Global
