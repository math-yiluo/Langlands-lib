import Langlands.Stabilization.Geometric.ProperExpansion

/-! The orbital and elliptic forms of the geometric coefficient comparison. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientFamilies

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D) (k : GeometricRange)

/-- Support inputs for summing the invariant and smaller stable distributions. -/
def FormSupport : Prop :=
  T.LocallyFinite {p | C.invariant k p ≠ 0} ∧ C.LowerDiscrete k ∧
    ∀ e, (C.proper.aux e).BoundedPreimages

/-- The invariant distribution on each geometric semisimple part. -/
def invariantBlocks : D.Blocks :=
  fun p => (D.A p).repr.symm (C.invariant k p)

/-- The invariant form of §2 in the chosen range. -/
def invariantForm (f : T.space) : ℂ :=
  D.blockSum (C.invariantBlocks k) f

/-- The quasi-split residual in (7.5) and (7.6), prior to proving stability. -/
def residualForm (_h : G.toMultipleGroup.IsQuasiSplit) (f : T.space) : ℂ :=
  C.invariantForm k f - D.blockSum (C.properSum k) f

/-- In the quasi-split case the defining condition is equality with the invariant form. -/
def endoscopicForm (f : T.space) : ℂ :=
  if G.toMultipleGroup.IsQuasiSplit then C.invariantForm k f
  else D.blockSum (C.properSum k) f

/-- The term on the invariant side of the comparison. -/
def invariantTerm (f : T.space) (γ : D.Γ) : ℂ :=
  C.invariant k γ.1 γ.2 * D.invariant γ f

/-- The endoscopic orbital summand. -/
def endoscopicTerm (f : T.space) (γ : D.Γ) : ℂ :=
  C.endoscopicCoordinates k γ.1 γ.2 * D.invariant γ f

/-- The residual summand on the full extended basis. -/
def residualTerm (f : T.space) (δ : D.ΔE) : ℂ :=
  C.residualCoordinates k δ.1 δ.2 * D.endoscopic δ f

/-- Index sets containing the supports, with no coefficient comparison imposed. -/
def Covers (E : Set D.Γ) (L : Set D.ΔE) : Prop :=
  (∀ γ : D.Γ, C.invariant k γ.1 γ.2 ≠ 0 → γ ∈ E) ∧
  (∀ γ : D.Γ, C.endoscopicCoordinates k γ.1 γ.2 ≠ 0 → γ ∈ E) ∧
  ∀ _h : G.toMultipleGroup.IsQuasiSplit, ∀ δ : D.ΔE,
    C.residualCoordinates k δ.1 δ.2 ≠ 0 → δ ∈ L

end Langlands.Stabilization.Geometric.CoefficientFamilies
