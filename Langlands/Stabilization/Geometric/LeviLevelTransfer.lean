import Langlands.Stabilization.Geometric.LeviLevelRows
import Langlands.Stabilization.Geometric.UnramifiedLeviTransfer

/-! # Applying Proposition 8.1 to the two changes of summation in Proposition 10.3 -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

namespace LeviCorrespondence

variable {G : GlobalKGroup F} {E : Type r} {D : LeviExtensionSum.{r,u,r,u} E}
    (C : LeviCorrespondence G D) (X : UnramifiedLeviSystem.{r,u,r})

/-- Product factorization on pp. 139–140 for one Levi and one datum.
`factor` is the transferred constant term on `V`. The optional product
records the unramified class when the index factors. -/
structure LevelProducts (R : D.Star) (d : D.Datum R) where
  pair : X.Pair
  datum : X.Datum pair
  model : X.LocalModel.{r,u,r,u,u,u} pair datum
  distinguished : Prop
  full : D.Extension R d ⊕ PLift (G.toMultipleGroup.IsQuasiSplit ∧ distinguished) ≃
    X.Ext pair datum
  weight : ∀ t, D.extensionWeight R d t = X.coeff pair datum (full (.inl t))
  unit : ∀ q, X.coeff pair datum (full (.inr q)) = 1
  product : D.Index R d → Option (X.datumClasses pair datum)
  factor : D.Index R d → ℂ
  missing : R ∉ C.matching → ∀ i, factor i = 0
  ordinary : ∀ i, C.I R d i = (product i).elim 0 fun l =>
    X.transferred pair (X.image pair datum l) * factor i
  proper : ∀ t i, D.value R d t i = (product i).elim 0 fun l =>
    X.stableFunction (X.target pair datum (full (.inl t)))
      (X.transport pair datum (full (.inl t)) l) * factor i
  self : ∀ q i, C.S R d i = (product i).elim 0 fun l =>
    X.stableFunction (X.target pair datum (full (.inr q)))
      (X.transport pair datum (full (.inr q)) l) * factor i
  other : G.toMultipleGroup.IsQuasiSplit → ¬ distinguished → ∀ i, C.S R d i = 0

end LeviCorrespondence

namespace CoefficientCase.Enlargement

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) (X : UnramifiedLeviSystem.{r,u,r})
    (U : Y.C.proper.reps.Index → Prop) (rM : A.Z.unramifiedClasses A.V S → ℂ)

/-- Identification of a product from an excluded datum with a ramified
unramified-transfer problem in the sense of Proposition 8.1. -/
def RamifiedImages : Prop :=
  ∀ x : Y.C.proper.Pair, ¬ U x.1 → ∀ d l,
    (Y.C.proper.aux x.1).image x.2 = some (Y.I.productE d l) →
    ∃ p m, X.DatumRamified p m ∧ Nonempty (X.LocalModel.{r,u,r,u,u,u} p m) ∧
      ∃ l', Y.I.leviTransferred rM l = X.transferred p (X.image p m l')

/-- The inputs at a proper Levi before the use of Proposition 8.1 to
extend the sum from the data for `V` to the data for `S`. -/
structure LeviLevelData (g : A.T.space) : Prop where
  transfer : ∀ d l e k, Y.D.transfer (Y.I.productE d l) (Y.I.product e k) =
    A.D.transfer d e * Y.I.transferRow l k
  other : ∀ x, (∀ d l, Y.I.productE d l ≠ x) → ∀ e k, Y.D.transfer x (Y.I.product e k) = 0
  elliptic : Y.C.EllipticInputs
  ramified : Y.RamifiedImages X U rM
  smaller : ∀ h, ∀ x ∈ Y.C.ΔEell, Y.D.admissibleΔE x → x ∉ Y.C.Δell → Y.C.bEll h x = 0
  large : ∀ d l, Y.I.productE d l ∈ Y.C.ΔEell → Y.I.leviTransferred rM l * A.D.endoscopic d g ≠ 0 →
    Y.D.admissibleΔE (Y.I.productE d l)
  ordinary : {y : A.D.Γ × A.Z.unramifiedClasses A.V S |
    Y.C.aEndEll (Y.I.product y.1 y.2) * rM y.2 * A.D.invariant y.1 g ≠ 0}.Finite
  proper : {x : Y.C.proper.Pair | Y.C.lower .elliptic x *
    Y.C.pairValue (Y.I.leviEndoscopicValue rM g) x ≠ 0}.Finite
  identity : ∀ h, {x | Y.C.bEll h x * Y.I.leviEndoscopicValue rM g x ≠ 0}.Finite

end CoefficientCase.Enlargement

/-- Splitting off the identity extension, discarding Levis not coming from
`G` and enlarging the set of data in (10.13). -/
def LeviLevelTransferStatement : Prop :=
  ∀ X : UnramifiedLeviSystem.{r,u,r},
  (∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {E : Type r}
    {D : LeviExtensionSum.{r,u,r,u} E} (C : LeviCorrespondence G D),
    (∀ R d, Nonempty (C.LevelProducts X R d)) → C.LocalFormula ∧ C.VanishingInput) ∧
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    (U : Y.C.proper.reps.Index → Prop) (rM : A.Z.unramifiedClasses A.V S → ℂ)
    (g : A.T.space), Y.LeviLevelData X U rM g → Y.LeviLevelInputs U rM g

end Langlands.Stabilization.Geometric
