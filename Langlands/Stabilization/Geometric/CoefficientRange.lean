import Langlands.Stabilization.Geometric.CoefficientRecursion

/-! # Returning to the elliptic coefficients on selected semisimple parts -/

open Langlands.Global

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricRange

/-- On any collection of parts closed under the contributing auxiliary
preimages, agreement of the invariant inputs propagates through both
coefficient recursions. The comparison may then use orbital coefficients
on any of those parts, retaining elliptic coefficients elsewhere. -/
def CoefficientRangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
    (P : ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T},
      CoefficientFamilies.{u,v,w,r} D → ζ.Part V → Prop),
    (∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      (C : CoefficientFamilies.{u,v,w,r} D) (p : ζ.Part V), P C p →
      C.invariant orbital p = C.invariant elliptic p) →
    (∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      (C : CoefficientFamilies.{u,v,w,r} D) (p : ζ.Part V), P C p →
      ∀ x : C.proper.Fibre p,
        C.lower orbital x.val.1 ≠ 0 ∨ C.lower elliptic x.val.1 ≠ 0 →
        let E := C.proper.aux x.val.1.1
        ∃ L : CoefficientFamilies.{u,v,w,r} E.basis,
          P L x.val.1.2.val.1 ∧ ∀ k, C.lower k x.val.1 = L.stable k E.quasiSplit x.val.1.2) →
    ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      (C : CoefficientFamilies.{u,v,w,r} D),
      (∀ p, P C p →
        C.properSum orbital p = C.properSum elliptic p ∧
        C.residualCoordinates orbital p = C.residualCoordinates elliptic p ∧
        C.endoscopicCoordinates orbital p = C.endoscopicCoordinates elliptic p) ∧
      ∀ k : ζ.Part V → GeometricRange, (∀ p, k p = orbital → P C p) →
        (C.EllipticComparison ↔
          (∀ γ ∈ C.ΓEell, D.admissibleΓ γ →
            C.endoscopicCoordinates (k γ.1) γ.1 γ.2 = C.invariant (k γ.1) γ.1 γ.2) ∧
          ∀ _h : G.toMultipleGroup.IsQuasiSplit, ∀ δ ∈ C.ΔEell, D.admissibleΔE δ →
            δ ∉ C.Δell → C.residualCoordinates (k δ.1) δ.1 δ.2 = 0)

end Langlands.Stabilization.Geometric
