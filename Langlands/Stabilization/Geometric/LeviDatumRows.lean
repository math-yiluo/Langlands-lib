import Langlands.Stabilization.Geometric.LeviCorrespondence
import Langlands.Stabilization.Geometric.LeviWeightedTerms

/-! # Proper and identity data in the Levi sums -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

namespace CoefficientFamilies

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D)

/-- The proper representatives retained by `U`, plus a single identity
datum precisely in the quasi-split case. -/
abbrev LeviDatum (U : C.proper.reps.Index → Prop) :=
  Subtype U ⊕ PLift G.toMultipleGroup.IsQuasiSplit

/-- Values on the proper data, extended by zero on irrelevant pairs. -/
def pairValue (W : D.ΔE → ℂ) (x : C.proper.Pair) : ℂ :=
  ((C.proper.aux x.1).image x.2).elim 0 W

/-- Coordinates for (10.9) or (10.13). `J` is the domain for the
identity datum. The proper coefficients use their stable zero extensions. -/
def datumRows (k : GeometricRange) (U : C.proper.reps.Index → Prop) (J : Set D.ΔE)
    (W : D.ΔE → ℂ) : LeviRows.{r,u} where
  Datum := C.LeviDatum U
  finiteDatum := by
    let := C.proper.reps.finite
    unfold LeviDatum
    infer_instance
  weight
    | .inl e => (C.proper.aux e.val).weight
    | .inr _ => 1
  Index
    | .inl e => ↥(C.proper.aux e.val).basis.Δ
    | .inr _ => ↥J
  coeff
    | .inl e, i => C.lower k ⟨e.val, i⟩
    | .inr _, i => C.residualCoordinates k i.val.1 i.val.2
  value
    | .inl e, i => C.pairValue W ⟨e.val, i⟩
    | .inr _, i => W i.val

end CoefficientFamilies

namespace OrbitalLevis

variable {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)

/-- The rows of (10.9) after transfer by (6.4). -/
def weightedRows (W : A.D.Γ → ℂ) : LeviRows.{r,u} :=
  A.C.datumRows orbital (fun _ => True) L.Δ (L.transferred W)

/-- The smaller-group hypotheses at one proper Levi in Theorem 10.1. -/
def WeightedInputs (W : A.D.Γ → ℂ) : Prop :=
  A.C.FormSupport orbital ∧ L.WeightedSupport W ∧ A.C.Covers orbital L.ΓE L.ΔE ∧
  (∀ h, ∀ δ ∈ L.ΔE, δ ∉ L.Δ → A.C.b h δ = 0) ∧
  ∀ e, (A.C.proper.aux e).weight ≠ 0

end OrbitalLevis

/-- Separate the identity datum and recover the extended orbital sum
from (10.9) on a proper Levi, with the invariant specialization for a
quasi-split Levi. -/
def LeviDatumRowsStatement : Prop :=
  (∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} (C : CoefficientFamilies.{u,v,w,r} D)
    (k : GeometricRange) (U : C.proper.reps.Index → Prop) (J : Set D.ΔE) (W : D.ΔE → ℂ),
    {x : C.proper.Pair | U x.1 ∧ C.lower k x * C.pairValue W x ≠ 0}.Finite →
    (G.toMultipleGroup.IsQuasiSplit →
      {δ ∈ J | C.residualCoordinates k δ.1 δ.2 * W δ ≠ 0}.Finite) →
    (C.datumRows k U J W).Supported ∧
    (C.datumRows k U J W).sum =
      (∑ᶠ x ∈ {x : C.proper.Pair | U x.1},
        ((C.proper.aux x.1).weight : ℂ) * C.lower k x * C.pairValue W x) +
      if G.toMultipleGroup.IsQuasiSplit then
        ∑ᶠ δ ∈ J, C.residualCoordinates k δ.1 δ.2 * W δ
      else 0) ∧
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A) (W : A.D.Γ → ℂ), L.WeightedInputs W →
    (L.weightedRows W).Supported ∧ (L.weightedRows W).sum = L.endoscopicWeighted W ∧
    (Function.support fun γ => A.C.aEnd γ * W γ).Finite ∧
    (A.G.toMultipleGroup.IsQuasiSplit → (∀ γ, A.C.a γ ≠ 0 → γ ∈ L.Γ) →
      L.endoscopicWeighted W = ∑ᶠ γ ∈ L.Γ, A.C.a γ * W γ)

end Langlands.Stabilization.Geometric
