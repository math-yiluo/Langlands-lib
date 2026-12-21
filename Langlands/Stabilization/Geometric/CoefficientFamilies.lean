import Langlands.Stabilization.Geometric.ProperTransfers

/-! # The two geometric coefficient recursions -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- The ordinary orbital coefficients (7.1) and the elliptic coefficients (7.3). -/
inductive GeometricRange
  | orbital
  | elliptic

/-- Input to a single induction step. The lower coefficients are on stable
auxiliary indices only. Finiteness is required separately in each target part. -/
structure CoefficientFamilies (D : DistributionBasis ζ V T) where
  proper : ProperTransfers.{u,v,w,r} D
  invariant : GeometricRange → ∀ p, D.gamma p →₀ ℂ
  lower : GeometricRange → proper.Pair → ℂ
  lowerEll : Set proper.Pair
  finite : ∀ k p, (Function.support fun x : proper.Fibre p => lower k x.val.1).Finite

namespace CoefficientFamilies

open GeometricRange

variable {D : DistributionBasis ζ V T} (C : CoefficientFamilies D)

/-- Support hypotheses for the invariant and smaller elliptic inputs.
The lower elliptic coefficients are extended by zero from admissible indices. -/
def EllipticInputs : Prop :=
  (∀ γ : D.Γ, C.invariant elliptic γ.1 γ.2 ≠ 0 → γ ∈ D.Γell ∧ D.admissibleΓ γ) ∧
  ∀ x, C.lower elliptic x ≠ 0 →
    x ∈ C.lowerEll ∧ (C.proper.aux x.1).basis.admissibleΔE x.2.val

/-- The extended elliptic indices, before any restriction by admissibility. -/
def ΔEell : Set D.ΔE :=
  {δ | (∃ γ ∈ D.Γell, D.inverse γ δ ≠ 0) ∨
    ∃ x ∈ C.lowerEll, (C.proper.aux x.1).image x.2 = some δ}

/-- The stable subset of the extended elliptic indices. -/
def Δell : Set D.ΔE := C.ΔEell ∩ D.Δ

/-- All invariant indices occurring in transfers of extended elliptic indices. -/
def ΓEell : Set D.Γ :=
  {γ | ∃ δ ∈ C.ΔEell, D.transfer δ γ ≠ 0}

/-- Coefficients on pairs mapping into one part, counting all preimages. -/
def lowerFibre (k : GeometricRange) (p : ζ.Part V) : C.proper.Fibre p →₀ ℂ :=
  Finsupp.ofSupportFinite _ (C.finite k p)

/-- The weight of the representative in a proper pair. -/
def weight {p : ζ.Part V} (x : C.proper.Fibre p) : ℂ :=
  (C.proper.aux x.val.1.1).weight

/-- Pullback of the stable basis vector along the transfer to its auxiliary group. -/
def pullback {p : ζ.Part V} (x : C.proper.Fibre p) : D.U p :=
  D.B p x.val.2

/-- The proper sum in (7.1) or (7.3) as a distribution in the given part. -/
def properSum (k : GeometricRange) (p : ζ.Part V) : D.U p :=
  CoefficientFibre.proper C.pullback C.weight (C.lowerFibre k p)

/-- Coordinates of the residual, taken on the entire extended basis. -/
def residualCoordinates (k : GeometricRange) (p : ζ.Part V) : D.delta p →₀ ℂ :=
  CoefficientFibre.stableCoeff (D.A p) (D.B p) (C.invariant k p) (C.properSum k p)

/-- Coordinates of the endoscopic distribution, with the distinguished term
present precisely in the quasi-split case. -/
def endoscopicCoordinates (k : GeometricRange) (p : ζ.Part V) : D.gamma p →₀ ℂ :=
  CoefficientFibre.endoscopicCoeff (D.A p) (D.B p) (C.properSum k p)
    (C.residualCoordinates k p) (decide G.toMultipleGroup.IsQuasiSplit)

/-- Ordinary invariant coefficient. -/
def a (γ : D.Γ) : ℂ := C.invariant orbital γ.1 γ.2

/-- Invariant elliptic coefficient, extended by zero in the input. -/
def aEll (γ : D.Γ) : ℂ := C.invariant elliptic γ.1 γ.2

/-- Endoscopic coefficient (7.1). -/
def aEnd (γ : D.Γ) : ℂ := C.endoscopicCoordinates orbital γ.1 γ.2

/-- Endoscopic elliptic coefficient (7.3) on admissible indices. -/
def aEndEll (γ : D.Γ) : ℂ := C.endoscopicCoordinates elliptic γ.1 γ.2

/-- Quasi-split coefficient before restriction to the stable basis. -/
def b (_h : G.toMultipleGroup.IsQuasiSplit) (δ : D.ΔE) : ℂ :=
  C.residualCoordinates orbital δ.1 δ.2

/-- Quasi-split elliptic coefficient on admissible indices, before restriction. -/
def bEll (_h : G.toMultipleGroup.IsQuasiSplit) (δ : D.ΔE) : ℂ :=
  C.residualCoordinates elliptic δ.1 δ.2

/-- Stable restriction for use in the next induction step. -/
def stable (k : GeometricRange) (_h : G.toMultipleGroup.IsQuasiSplit) (δ : ↥D.Δ) : ℂ :=
  C.residualCoordinates k δ.val.1 δ.val.2

/-- Global Theorem 1 on the specified group at this set of places. -/
def EllipticComparison : Prop :=
  (∀ γ ∈ C.ΓEell, D.admissibleΓ γ → C.aEndEll γ = C.aEll γ) ∧
  ∀ h, ∀ δ ∈ C.ΔEell, D.admissibleΔE δ → δ ∉ C.Δell → C.bEll h δ = 0

end CoefficientFamilies

end Langlands.Stabilization.Geometric
