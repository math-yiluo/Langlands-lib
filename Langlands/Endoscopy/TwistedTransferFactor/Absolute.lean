import Langlands.Endoscopy.Transfer.Conventions
import Langlands.Endoscopy.TransferFactor.Invariant

/-! # Corrected relative factors and absolute normalization on the matching locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.TwistedTransferFactor

open LocalDuality SimultaneousTransfer Langlands.GroupScheme

universe u v

/-- The two sign conventions of KS (2012), §§5.3–5.4. -/
inductive Convention where
  | prime
  | renormalized

/-- The discriminant and the absolute scalar are kept separate. -/
def Convention.product {X : Type v} (n : Convention) (B : Transfer.FactorTerms X) : X → ℂˣ :=
  match n with
  | .prime => B.prime
  | .renormalized => B.renormalized

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Inputs for the Tate–Nakayama evaluation of the twisted splitting class. -/
structure SplittingTerm where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus T.toGrp
  κ : fixedDual (torusAction F (AlgebraicClosure F) T)
  invariant : TorusH1 F (AlgebraicClosure F) T

/-- The pair-dependent cycles encode the relative third term alone. -/
structure RelativeTerms (X : Type v) where
  splitting : X → SplittingTerm F
  data : Bifactor F X

variable {F} {X : Type v}

/-- The unique pairing value of the splitting class with the fixed dual element. -/
def SplittingTerm.value (s : SplittingTerm F) : ℂˣ :=
  (TransferFactor.existsUnique_hasTorusValue F (AlgebraicClosure F) s.T s.torus s.κ s.invariant).choose

namespace RelativeTerms

variable (R : RelativeTerms F X)

/-- Product of the restricted-root orbit factors at one match. -/
def II (x : X) := (R.data.roots x).deltaII

/-- The third term is a pairing on two cycles attached to an ordered pair of matches. -/
def III (x y : X) : ℂˣ :=
  let c := R.data.cycles x y
  c.pairing.pair c.geometric c.dual

/-- Corrected relative product with the discriminant omitted. -/
def relative (n : Convention) (x y : X) : ℂˣ :=
  let i := (R.splitting x).value / (R.splitting y).value
  let ii := R.II x / R.II y
  match n with
  | .prime => (i * R.III x y)⁻¹ * ii
  | .renormalized => i * ii⁻¹ * R.III x y

/-- Relative product for raw orbital integrals with discriminant `iv`. -/
def rawRelative (n : Convention) (iv : X → ℂˣ) (x y : X) : ℂˣ :=
  R.relative n x y * (iv x / iv y)

/-- At a reference match `o`, the relative third term gives a one-variable term. -/
def atReference (o : X) : Transfer.FactorTerms X where
  newI x := (R.splitting x).value
  II := R.II
  III x := R.III x o

end RelativeTerms

/-- An absolute factor on the matching locus before multiplication by the discriminant.
The condition is meaningful also on the empty locus. -/
def IsAbsolute (R : RelativeTerms F X) (n : Convention) (Δ : X → ℂˣ) : Prop :=
  ∀ x y, Δ x / Δ y = R.relative n x y

/-- Both corrected conventions have the same transitivity criterion. The absolute
factor for either convention is the product at any reference match times a unique
scalar when a reference exists. Restoring the discriminant gives the raw ratios. -/
def AbsoluteStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : Type v} (R : RelativeTerms F X),
    (∀ x, let s := R.splitting x
          HasTorusValue F (AlgebraicClosure F) s.T s.κ s.invariant s.value) ∧
    (∀ x y, R.relative .prime x y = R.data.relative x y *
        ((R.splitting x).value / (R.splitting y).value)⁻¹ ∧
      R.relative .renormalized x y = (R.relative .prime x y)⁻¹) ∧
    (∀ n, R.data.Transitive ↔ ∃ Δ, IsAbsolute R n Δ) ∧
    (∀ n (Δ : X → ℂˣ) (iv : X → ℂˣ), IsAbsolute R n Δ ↔
      ∀ x y, (Δ x * iv x) / (Δ y * iv y) = R.rawRelative n iv x y) ∧
    (R.data.Transitive → ∀ n (o : X),
      IsAbsolute R n (n.product (R.atReference o)) ∧
      (∀ Δ, IsAbsolute R n Δ ↔ ∃! e : ℂˣ, ∀ x, Δ x = e * n.product (R.atReference o) x) ∧
      ∀ c : ℂˣ, ∃! Δ, IsAbsolute R n Δ ∧ Δ o = c)

end Langlands.Endoscopy.TwistedTransferFactor
