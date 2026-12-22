import Langlands.Stabilization.Global.HeckePositive
import Mathlib.Order.Prod.Lex.Basic

/-! # Leading orbits from products of local standard character expansions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global

universe u i r k z x d e s h m j v w t o p

namespace PositiveCharacters

/-- A local character expansion. A term remembers both a standard module
and a triple. Several terms can have the same outer orbit. -/
structure LocalRows (I : Type k) where
  Orbit : Type d
  trivial : Orbit → Prop
  Std : Type e
  Triple : Type d
  terms : I → Finset Triple
  standard : Triple → Std
  orbit : Triple → Orbit
  gamma : Triple → ℝ
  positive : ∀ b, 0 < gamma b
  norm : Std → ℝ
  dim : Std → ℕ
  orbitNorm : Orbit → ℝ
  orbitDim : Orbit → ℕ
  lead : I → Std
  n : I → Std → ℤ
  unit : ∀ i, n i (lead i) = 1
  lower : ∀ i a, n i a ≠ 0 → a ≠ lead i → norm a < norm (lead i)
  pairing : Triple → ℂ
  support : ∀ b, pairing b ≠ 0 →
    orbitNorm (orbit b) = norm (standard b) ∧ dim (standard b) ≤ orbitDim (orbit b)
  identity : ∀ b, pairing b ≠ 0 → orbitDim (orbit b) = dim (standard b) →
    trivial (orbit b) ∧ 0 < pairing b
  first : I → Triple
  occurs : ∀ i, first i ∈ terms i ∧ standard (first i) = lead i ∧ pairing (first i) ≠ 0
  dimension : ∀ i, orbitDim (orbit (first i)) = dim (lead i)

namespace LocalRows
variable {I : Type k} (R : LocalRows.{k,d,e} I)

def coeff (l : I) (b : R.Triple) : ℂ := (R.n l (R.standard b) : ℂ) * R.pairing b

def leading (i : I) := R.orbit (R.first i)

def entry (o : R.Orbit) (l : I) : ℂ :=
  ∑ b ∈ R.terms l, if R.orbit b = o then R.coeff l b * R.gamma b else 0

def weight (i : I) : ℝ ×ₗ ℕᵒᵈ :=
  toLex (R.orbitNorm (R.leading i), OrderDual.toDual (R.orbitDim (R.leading i)))

def Triangular : Prop := ∀ l, ∀ b ∈ R.terms l, R.coeff l b ≠ 0 →
  R.orbitNorm (R.orbit b) ≤ R.orbitNorm (R.leading l) ∧
  (R.orbitNorm (R.orbit b) = R.orbitNorm (R.leading l) →
    R.orbitDim (R.leading l) ≤ R.orbitDim (R.orbit b) ∧
    (R.orbitDim (R.leading l) = R.orbitDim (R.orbit b) → 0 < R.coeff l b))

end LocalRows

/-- Products of local compatible tests over a finite set of places. The
indices retain the full global labels, including repeated localizations. -/
structure Products (V : Type) {I : Type k} {X : Type x} (χ : I → X → ℂ) (c : I → ℝ) where
  indices : Finset I
  nonempty : indices.Nonempty
  S : Finset V
  rows : S → LocalRows.{k,d,e} ↥indices
  test : ↥indices → X
  mult : ↥indices → ℝ
  positive : ∀ l, 0 < mult l
  factors : ∀ i, ∀ l : ↥indices, χ l.val (test i) =
    (∏ q, (rows q).entry ((rows q).leading i) l) * mult l
  outside : ∀ i l, l ∉ indices → (c l : ℂ) * χ l (test i) = 0

end PositiveCharacters

open PositiveCharacters

namespace FamilySystem.Expansion
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {C : ComponentTerms.{s,h}} {A : FamilySystem.{u,i,r} D L a}
  {B : SpectralSide.{s,h,m,j} C} (E : FamilySystem.Expansion.{u,i,r,s,h,m,j,k,z} A B)
  (P : PlaceExpansion.{s,h,v,w,t,o,p} C)

/-- At the distinguished place, each nontrivial supplementary term uses
one nontrivial local orbit, up to a test-independent scalar. -/
structure Distinguished (U : Finset P.T) (R : Products.{k,m,d,e} (Place F) E.character E.c) where
  q : R.S
  here : ↥R.indices → P.Hv
  away : ↥R.indices → P.Hw
  product : ∀ i, B.member (R.test i) = P.prod (here i) (away i)
  row : ∀ τ ∈ U, ¬P.trivialR τ → (∀ i, P.Θ τ (here i) = 0) ∨ ∃ o : (R.rows q).Orbit,
    ¬(R.rows q).trivial o ∧ ∃ z : ℂ, ∀ i, P.Θ τ (here i) =
      if o = (R.rows q).leading i then z else 0

end FamilySystem.Expansion

/-- Construction of leading blocks both with and without a supplementary sum. -/
def OrbitProductsStatement : Prop :=
  (∀ {I : Type k} (R : LocalRows.{k,d,e} I), R.Triangular ∧
    (∀ i, R.trivial (R.leading i)) ∧ (∀ i, 0 < R.entry (R.leading i) i)) ∧
  (∀ (V : Type) {I : Type k} {X : Type x} (χ : I → X → ℂ) (c : I → ℝ)
    (R : Products.{k,x,d,e} V χ c), ∃ B : PositiveCharacters.OrbitBlock V χ c,
      B.indices = R.indices ∧ B.S = R.S) ∧
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{s,h}} {A : FamilySystem.{u,i,r} D L a}
    {B : SpectralSide.{s,h,m,j} C} (E : FamilySystem.Expansion.{u,i,r,s,h,m,j,k,z} A B)
    (P : PlaceExpansion.{s,h,v,w,t,o,p} C) (U : Finset P.T)
    (R : Products.{k,m,d,e} (Place F) E.character E.c), E.Distinguished P U R →
    ∃ Z : E.OrbitBlock P U, Z.indices = R.indices ∧ Z.S = R.S

end Langlands.Stabilization.Global
