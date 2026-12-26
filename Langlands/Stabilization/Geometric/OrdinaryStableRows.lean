import Langlands.Stabilization.Geometric.OrdinaryLevelInduction

/-! # Stable level expansion on an entire semisimple part -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]

namespace OrbitalLevis.Level

variable {B : CoefficientCase.{0,0,0,0} F} {L : OrbitalLevis B}
    {S : Finset (Place F)} (X : L.Level S)

/-- The term `M = G` with the sum restricted to stable bounded classes. -/
def stableUnitRow (q : B.G.toMultipleGroup.IsQuasiSplit) (δ : B.D.ΔE) : ℂ :=
  ∑ᶠ l ∈ X.full.I.stableEllipticClasses X.full.C,
    X.full.C.bEll q (X.full.I.productE δ l) * X.full.I.stableUnramifiedOrbital X.unit l

end OrbitalLevis.Level

namespace OrdinaryFamily.Solution.Levels.StableLevels

variable {A : OrdinaryFamily F} {U : A.Solution} {D : U.Levels}
    (R : D.StableLevels) (i : ↥A.settings)

/-- At a large set of places, the second factor of a stable product is
stable. `Products` supplies the corresponding first-factor condition. -/
def StableFactors : Prop :=
  ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S, ∀ d l,
    (D.X i S h).full.I.productE d l ∈ (D.X i S h).full.D.Δ →
      l ∈ (D.X i S h).full.I.stableClasses

/-- All coefficients on a part, including the zeros outside the induced
domain, with one threshold for the whole part. -/
def StableRows (q : i.val.G.toMultipleGroup.IsQuasiSplit) (p : i.val.ζ.Part i.val.V) : Prop :=
  ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S, ∀ d : i.val.D.delta p,
    (U.problem i).C.residualCoordinates .orbital p d =
      (D.X i S h).stableUnitRow q ⟨p,d⟩ +
      (D.X i S h).properStableRow (D.W i) (R.quasi i q) (R.sM i S h) ⟨p,d⟩

end OrdinaryFamily.Solution.Levels.StableLevels

/-- The stable version of (10.11) for use in the comparison of two
hyperspecial choices at `V` containing both exceptional sets. -/
def OrdinaryStableRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F}, A.Inputs → ∀ {U : A.Solution} {D : U.Levels}
      (R : D.StableLevels) (Q : Set ↥A.settings),
    (∀ i ∈ Q, R.LocalInputs i) →
    (∀ i ∈ Q, ∀ e, let n := (A.system U.a).next i e
      n ∈ Q ∧ D.Products n ∧ D.GlobalOne n) →
    ∀ i ∈ Q, R.Vram i ∪ R.Vfund i ⊆ i.val.V → D.Products i → D.GlobalOne i →
      OrdinaryFamily.Solution.Levels.StableLevels.StableFactors (D := D) i →
      ∀ q : i.val.G.toMultipleGroup.IsQuasiSplit, D.GlobalOnePrime i ∧
        ∀ p, R.StableRows i q p ∧
          ∀ d : i.val.D.delta p, (⟨p,d⟩ : i.val.D.ΔE) ∉ i.val.D.Δ →
            (U.problem i).C.residualCoordinates .orbital p d = 0

end Langlands.Stabilization.Geometric
