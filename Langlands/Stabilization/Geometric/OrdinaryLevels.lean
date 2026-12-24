import Langlands.Stabilization.Geometric.OrdinaryRecursion
import Langlands.Stabilization.Geometric.GeometricCorollary

/-! # Ordinary coefficients across sets of places -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F]

namespace OrdinaryFamily

/-- All coefficients in the family come from a single solution, including
those used at the enlarged sets of places. -/
structure Solution (A : OrdinaryFamily F) where
  a : A.Coordinates
  extracts : A.Extracts a
  b : ∀ i, (A.system a).Lower i
  solves : (A.system a).IsSolution b

namespace Solution

variable {A : OrdinaryFamily F} (U : A.Solution)

abbrev problem (i : ↥A.settings) := (A.system U.a).problem i (U.b i)

/-- An enlargement uses an actual elliptic member of this solution, and
elliptic products have elliptic first component as in §2. -/
def Enlarged [DecidableEq (Place F)] {B : CoefficientCase.{0,0,0,0} F}
    {S : Finset (Place F)} (Y : B.Enlargement S) : Prop :=
  (∃ i, U.problem i = ⟨B.G, B.Z, B.ζ, S, Y.T, Y.D, Y.C⟩ ∧
    i.val.UsesRange (A.large i.val.V) elliptic) ∧
  ∀ μ k, Y.I.product μ k ∈ Y.D.Γell → μ ∈ B.D.Γell

variable [DecidableEq (Place F)]

/-- The proper Levis and the sufficiently large levels in the invariant
expansion are taken from the same solution. -/
structure Levels where
  L : ∀ i, OrbitalLevis (U.problem i)
  member : ∀ i j, ∃ m, U.problem m = ((L i).levi j).M
  W : ∀ i, (L i).WeylOrders
  X : ∀ (i : ↥A.settings) S, i.val.V ⊆ S → (L i).Level S
  enlarged : ∀ i : ↥A.settings, ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
    U.Enlarged (X i S h).full ∧ ∀ j, U.Enlarged ((X i S h).sub j)
  restriction : ∀ i j, ((L i).levi j).RestrictionLaws
  discrete : ∀ i : ↥A.settings, i.val.T.DiscreteIndices (L i).ΓE
  induction : ∀ i e, (L i).InductionTransfer e (L ((A.system U.a).next i e))
  expansion : ∀ i, OrbitalLevis.InvariantFormula (W i) (X i)

namespace Levels

variable {U} (D : U.Levels)

/-- Elliptic support and restriction to the first component. -/
def EllipticSupport : Prop :=
  ∀ i : ↥A.settings, ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
    (D.X i S h).full.EllipticInputs ∧ ∀ j, ((D.X i S h).sub j).EllipticInputs

def ordinaryData (h : D.EllipticSupport) (i : ↥A.settings) : (D.L i).OrdinaryData :=
  ⟨D.W i, D.X i, D.restriction i, D.discrete i, h i, D.expansion i⟩

/-- Levi induction, the invariant expansion on a whole part with a common
threshold, and detection on the extended domains. -/
def Conclusions : Prop :=
  D.EllipticSupport ∧ ∀ i, let B := U.problem i
    (∀ j, ∃ m, U.problem m = ((D.L i).levi j).M ∧
      (U.problem m).G.inductionRank < B.G.inductionRank) ∧
    B.D.LocalVariation orbital ∧
    (∀ γ, B.C.a γ ≠ 0 → γ ∈ (D.L i).Γ) ∧
    (∀ p, ∀ᶠ S in atTop, ∀ h : B.V ⊆ S,
      B.C.invariantBlocks orbital p = (D.X i S h).block (D.W i) p) ∧
    (D.L i).InvariantGenerated ∧ (D.L i).ProperGenerated ∧ (D.L i).ResidualGenerated ∧
    A.Criteria i orbital (Or.inl rfl) B.C (D.L i).ΓE (D.L i).ΔE

end Levels
end Solution
end OrdinaryFamily

/-- Construction across the ordinary and enlarged levels, using the
invariant formula (2.8) and local induction and transfer hypotheses. -/
def OrdinaryLevelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    (A : OrdinaryFamily F), A.Inputs →
    Nonempty A.Solution ∧ Subsingleton A.Solution ∧ ∀ U : A.Solution,
      A.Conclusions U.a ∧ ∀ D : U.Levels, D.Conclusions

end Langlands.Stabilization.Geometric
