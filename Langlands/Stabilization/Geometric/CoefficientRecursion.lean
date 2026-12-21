import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! # The recursive coefficient equations and their elliptic support -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- An induction measure with the quasi-split case first at fixed dimension. -/
def GlobalKGroup.inductionRank (G : GlobalKGroup F) : ℕ :=
  2 * (G.component G.nonempty.some).derivedDimension +
    if G.toMultipleGroup.IsQuasiSplit then 0 else 1

/-- Right side of (7.1) or (7.3) for a proposed residual vector in one part. -/
def CoefficientFamilies.expanded (C : CoefficientFamilies D) (k : GeometricRange)
    (p : ζ.Part V) (b : D.delta p →₀ ℂ) (γ : D.gamma p) : ℂ :=
  (∑ x ∈ (C.lowerFibre k p).support, C.weight x * C.lower k x.val.1 *
    D.transfer ⟨p, x.val.2⟩ ⟨p, γ⟩) +
  if G.toMultipleGroup.IsQuasiSplit then
    ∑ δ ∈ b.support, b δ * D.transfer ⟨p, δ⟩ ⟨p, γ⟩
  else 0

open GeometricRange

/-- The proper terms descend in rank, have the required evaluation on matched
tests, and give the coefficient recursions with unique quasi-split inversion.
The elliptic input support implies the extended support bounds. -/
def CoefficientRecursionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D),
    (∀ e, (C.proper.aux e).H.inductionRank < G.inductionRank) ∧
    (C.proper.Matches → ∀ p (x : C.proper.Fibre p) f f',
      (C.proper.aux x.val.1.1).Match f f' →
      (C.pullback x).val f = (C.proper.aux x.val.1.1).basis.endoscopic x.val.1.2.val f') ∧
    (∀ k p γ, C.endoscopicCoordinates k p γ =
      C.expanded k p (C.residualCoordinates k p) γ) ∧
    (∀ k p δ, C.residualCoordinates k p δ =
      (∑ γ ∈ (C.invariant k p).support,
        C.invariant k p γ * D.inverse ⟨p, γ⟩ ⟨p, δ⟩) -
      ∑ x ∈ (C.lowerFibre k p).support,
        C.weight x * C.lower k x.val.1 * Finsupp.single x.val.2 (1 : ℂ) δ) ∧
    (G.toMultipleGroup.IsQuasiSplit → ∀ k p,
      C.endoscopicCoordinates k p = C.invariant k p ∧
      ∀ b, (∀ γ, C.expanded k p b γ = C.invariant k p γ) ↔ b = C.residualCoordinates k p) ∧
    D.Γell ⊆ C.ΓEell ∧
    (C.EllipticInputs →
      (∀ δ : D.ΔE, C.residualCoordinates elliptic δ.1 δ.2 ≠ 0 → δ ∈ C.ΔEell) ∧
      (∀ γ, C.aEndEll γ ≠ 0 → γ ∈ C.ΓEell))

end Langlands.Stabilization.Geometric
