import Langlands.Stabilization.Geometric.GeometricLeviExpansion
import Langlands.Stabilization.Geometric.LeviEllipticTerms
import Langlands.Stabilization.Geometric.InvariantLevel

/-! # The two sums at a proper Levi in the proof of Proposition 10.3 -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    (U : Y.C.proper.reps.Index → Prop) (rM : A.Z.unramifiedClasses A.V S → ℂ)
    (g : A.T.space)

/-- The datum rows of (10.13) for the Levi `A`, with `g` the constant term. -/
def levelRows : LeviRows.{r,u} :=
  Y.C.datumRows .elliptic U Y.D.Δ (Y.I.leviEndoscopicValue rM g)

/-- Stable value on products with a stable unramified factor, extended by zero. -/
def levelStableValue (sM : Y.I.Stable → ℂ) (x : Y.D.ΔE) : ℂ :=
  ∑ᶠ y ∈ {y : A.D.ΔE × Y.I.Stable | Y.I.productE y.1 y.2 = x},
    Y.I.stableClasses.indicator sM y.2 * A.D.endoscopic y.1 g

/-- The stable local term on p. 139. Only the identity datum contributes. -/
def levelStable (sM : Y.I.Stable → ℂ) : ∀ d, (Y.levelRows U rM g).Index d → ℂ
  | .inl _, _ => 0
  | .inr _, i => Y.levelStableValue g sM i.val

/-- Transfer, elliptic induction, admissibility and support used on pp. 140–141.
`outside` is the vanishing required outside the data unramified away from `V`. -/
structure LeviLevelInputs : Prop where
  transfer : ∀ d l e k, Y.D.transfer (Y.I.productE d l) (Y.I.product e k) =
    A.D.transfer d e * Y.I.transferRow l k
  other : ∀ x, (∀ d l, Y.I.productE d l ≠ x) → ∀ e k, Y.D.transfer x (Y.I.product e k) = 0
  elliptic : Y.C.EllipticInputs
  outside : ∀ x : Y.C.proper.Pair, ¬ U x.1 → ∀ d l,
    (Y.C.proper.aux x.1).image x.2 = some (Y.I.productE d l) → Y.I.leviTransferred rM l = 0
  smaller : ∀ h, ∀ x ∈ Y.C.ΔEell, Y.D.admissibleΔE x → x ∉ Y.C.Δell → Y.C.bEll h x = 0
  large : ∀ d l, Y.I.productE d l ∈ Y.C.ΔEell → Y.I.leviTransferred rM l * A.D.endoscopic d g ≠ 0 →
    Y.D.admissibleΔE (Y.I.productE d l)
  ordinary : {y : A.D.Γ × A.Z.unramifiedClasses A.V S |
    Y.C.aEndEll (Y.I.product y.1 y.2) * rM y.2 * A.D.invariant y.1 g ≠ 0}.Finite
  proper : {x : Y.C.proper.Pair | Y.C.lower .elliptic x *
    Y.C.pairValue (Y.I.leviEndoscopicValue rM g) x ≠ 0}.Finite
  identity : ∀ h, {x | Y.C.bEll h x * Y.I.leviEndoscopicValue rM g x ≠ 0}.Finite

/-- Largeness condition for the stable term on the same test. -/
def StableLarge (sM : Y.I.Stable → ℂ) : Prop :=
  ∀ d l, l ∈ Y.I.stableClasses → Y.I.productE d l ∈ Y.C.ΔEell →
    sM l * A.D.endoscopic d g ≠ 0 → Y.D.admissibleΔE (Y.I.productE d l)

end CoefficientCase.Enlargement

/-- The endoscopic and stable sums after transport to one proper Levi, with
finite support on the given test. The last support hypothesis is supplied by
`LeviComparisonFormula` when the ambient group is quasi-split. -/
def LeviLevelRowsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    (U : Y.C.proper.reps.Index → Prop) (rM : A.Z.unramifiedClasses A.V S → ℂ)
    (g : A.T.space), Y.LeviLevelInputs U rM g →
    (Y.levelRows U rM g).Supported ∧
    (Function.support fun e => Y.I.leviEndoscopicCoefficient Y.C rM e * A.D.invariant e g).Finite ∧
    (Y.levelRows U rM g).sum = ∑ᶠ e, Y.I.leviEndoscopicCoefficient Y.C rM e * A.D.invariant e g ∧
    ∀ (h : A.G.toMultipleGroup.IsQuasiSplit) (sM : Y.I.Stable → ℂ), Y.StableLarge g sM →
      (∀ d, (Function.support fun i =>
        (Y.levelRows U rM g).coeff d i * Y.levelStable U rM g sM d i).Finite) →
      (Function.support fun d => Y.I.leviStableCoefficient Y.C h sM d * A.D.endoscopic d g).Finite ∧
      (Y.levelRows U rM g).evaluate (Y.levelStable U rM g sM) =
        ∑ᶠ d, Y.I.leviStableCoefficient Y.C h sM d * A.D.endoscopic d g

end Langlands.Stabilization.Geometric
