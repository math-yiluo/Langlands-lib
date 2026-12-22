import Langlands.Stabilization.Geometric.OrbitalDomains
import Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # The invariant coefficient expansion at an enlarged set of places -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

/-- Elliptic data at `S` and the indexed product with the unramified classes
outside the original place set. The group and central data are unchanged. -/
structure CoefficientCase.Enlargement (A : CoefficientCase.{u,v,w,r} F)
    (S : Finset (Place F)) where
  T : GeometricTests A.ζ S
  D : DistributionBasis A.ζ S T
  C : CoefficientFamilies.{u,v,w,r} D
  P : GlobalCentralTorus.UnramifiedProduct A.D D
  I : P.Indexed

namespace CoefficientCase.Enlargement

variable (Y : A.Enlargement S)

/-- Elliptic support at `S` and the preimage condition of §2, p. 31. -/
def EllipticInputs : Prop :=
  Y.C.EllipticInputs ∧ ∀ μ k, Y.I.product μ k ∈ Y.D.Γell → μ ∈ A.D.Γell

/-- The inner sum for an individual Levi basis vector, before restriction. -/
def row (r : A.Z.unramifiedClasses A.V S → ℂ) (μ : A.D.Γ) : ℂ :=
  ∑ᶠ k ∈ Y.P.ellipticClasses, Y.C.aEll (Y.I.product μ k) * r k

/-- Only finitely many unramified orbital integrals contribute at `μ`. -/
def FiniteRow (r : A.Z.unramifiedClasses A.V S → ℂ) (μ : A.D.Γ) : Prop :=
  {k ∈ Y.P.ellipticClasses | Y.C.aEll (Y.I.product μ k) * r k ≠ 0}.Finite

end CoefficientCase.Enlargement

namespace OrbitalLevis

variable (L : OrbitalLevis A)

/-- Orders of the relative Weyl groups for the fixed minimal Levi. -/
structure WeylOrders where
  ambient : ℕ
  levi : L.Index → ℕ
  ambient_pos : 0 < ambient
  levi_pos : ∀ i, 0 < levi i

/-- Multiplicity in the sum over standard and nonstandard Levis containing the minimum. -/
def WeylOrders.ratio {L : OrbitalLevis A} (W : L.WeylOrders) (i : L.Index) : ℂ :=
  (W.levi i : ℂ) / (W.ambient : ℂ)

/-- Common enlargement for `G` and all proper Levis. The test `unit` is the
unramified unit and `r i` gives the unramified weighted orbital integrals for `i`.
These inputs only enter the ordinary formula through their indicated values. -/
structure Level (S : Finset (Place F)) where
  full : A.Enlargement S
  unit : full.P.tests
  sub : ∀ i, (L.levi i).M.Enlargement S
  r : ∀ i, (L.levi i).M.Z.unramifiedClasses (L.levi i).M.V S → ℂ

variable {L}

namespace Level

variable (X : L.Level S)

/-- Full-group contribution, with Weyl ratio one. -/
def fullRow (γ : A.D.Γ) : ℂ := X.full.I.aEllS X.full.C X.unit γ

/-- The proper contribution after extending the elliptic functional linearly
along the adjoint restriction of `γ`. -/
def restricted (i : L.Index) (γ : A.D.Γ) : ℂ :=
  ∑ᶠ μ, (L.levi i).resΓ γ μ * (X.sub i).row (X.r i) μ

/-- Proper Levi part of (2.8) with the Weyl multiplicities. -/
def properRow (W : L.WeylOrders) (γ : A.D.Γ) : ℂ :=
  ∑ᶠ i, W.ratio i * X.restricted i γ

/-- The ordinary expansion (2.8) at one coordinate, including finiteness
for the bounded classes that occur at that coordinate. -/
def FormulaAt (W : L.WeylOrders) (γ : A.D.Γ) : Prop :=
  X.full.FiniteRow (X.full.P.unramifiedOrbital X.unit) γ ∧
  (∀ i μ, (L.levi i).resΓ γ μ ≠ 0 → (X.sub i).FiniteRow (X.r i) μ) ∧
  A.C.a γ = X.fullRow γ + X.properRow W γ

/-- Induced proper term projected onto the semisimple part `p`. -/
def induced (i : L.Index) (p : A.ζ.Part A.V) : (L.levi i).M.D.Γ → A.D.U p :=
  fun μ => (X.sub i).row (X.r i) μ • (L.levi i).indΓ μ p

/-- Distribution on `p` obtained by inducing *before* taking coordinates. -/
def block (W : L.WeylOrders) (p : A.ζ.Part A.V) : A.D.U p :=
  (∑ᶠ j, X.fullRow ⟨p, j⟩ • A.D.A p j) +
    ∑ᶠ i, W.ratio i • ∑ᶠ μ, X.induced i p μ

end Level

/-- Invariant trace formula input, with the threshold for `S` allowed to
depend on the individual basis vector. -/
def InvariantFormula (W : L.WeylOrders)
    (X : ∀ S, A.V ⊆ S → L.Level S) : Prop :=
  ∀ γ, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, (X S h).FormulaAt W γ

end OrbitalLevis

end Langlands.Stabilization.Geometric
