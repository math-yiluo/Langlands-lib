import Langlands.Endoscopy.Weighted.PinnedEllipticDescent
import Langlands.Endoscopy.Weighted.EllipticCenterGeometryProof
import Langlands.Endoscopy.Weighted.RootFamilyGeometryProof
import Langlands.Endoscopy.Weighted.RootFamilyCentralizersProof
import Langlands.Endoscopy.Weighted.PinnedRootFamilyProof
import Langlands.Endoscopy.Weighted.PinnedRootCoversProof
import Langlands.Endoscopy.Weighted.RootFamilySelectionProof
import Langlands.Endoscopy.Weighted.EllipticDescentProof

/-! # Common elliptic parameters for the pinned families: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u

/-- `PinnedEllipticDescentStatement` from the centre geometry and indices of the
two families, both centralizer operations, the pinned fixed centres, the pinned
covers, the selection of the Levi diagram and the coefficient comparison. -/
theorem pinnedEllipticDescent_of {k Γ : Type} [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    {D K B : BasedDatum.{0,0,0}} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hG : RootFamilyGeometryStatement D K B Γ E)
    (hC : RootFamilyCentralizersStatement D K B Γ E)
    (hR : PinnedRootFamilyStatement k Γ D K B E)
    (hP : PinnedRootCoversStatement k Γ D K B E)
    (hS : RootFamilySelectionStatement D K B Γ E)
    (hD : ∀ Λ : Type, EllipticDescentStatement.{u,0,0} D K B Γ E Λ) :
    PinnedEllipticDescentStatement k Γ D K B E := by
  intro π S F p Q hQ
  -- The centre geometry, the indices and both centralizer operations.
  obtain ⟨g, hind⟩ := hG S F
  obtain ⟨hproj, hmatch, ⟨N, hNr, hNd, hNbar, hNeps⟩, U, hU⟩ := hC S F g
  obtain ⟨hcompat, hprod, -, -⟩ :=
    ellipticCenterGeometry.{u,0,0} D K B Γ E S.Bar F.diagram (F.geometry g) U
  -- The pinned covers at each common index and the selected diagrams.
  have hcov : ∀ x, (Q x).Compatible ∧ (Q x).LieDiagram := fun x => hP π S F p x (Q x)
  have hready : ∀ x, ∃ h : ((Q x).covers (hcov x).1).Ready g N,
      ∀ W : DiagramLeviTransfer (((Q x).covers (hcov x).1).selected g N h).data,
        IsDiagramIsogeny (Q x).table W.ψ ∧ W.ρ.first = (Q x).first.onDatum ∧
          W.ρ.second = (Q x).second.onDatum :=
    fun x => hS S F g N hNr x _ _ ((Q x).covers (hcov x).1) (hQ x (hcov x).1)
  choose ready hW using hready
  -- The change of parameters and the coefficients through (20).
  obtain ⟨heJ, heI, hfib, hsplitI, hsplitJ, hsurj, hjac, P, hPx⟩ :=
    hD S.Bar F.diagram (F.geometry g) N
      (fun x => ((Q x).covers (hcov x).1).selected g N (ready x))
  choose hreal hcoef using hPx
  -- The transfer and coroot data supplied by `Coefficients`.
  have hWc := fun x => (hcoef x).2.2.2.2.2.2.2
  choose W c hc using hWc
  exact ⟨{
    centers := hR π S F p
    parameters := ⟨hind, hcompat, hprod, heJ, heI, hfib, hsplitI, hsplitJ, hjac⟩
    geometry := g
    projected := hproj
    matching := hmatch
    N := N
    directions := hNr
    original := hNd
    barRoots := hNbar
    epsRoots := hNeps
    spaces := U
    roots := hU
    projections := hsurj
    lie := fun x => (hcov x).2
    compatible := fun x => (hcov x).1
    ready := ready
    P := P
    realizes := hreal
    coefficients := hcoef
    W := W
    isogeny := fun x => (hW x (W x)).1
    first := fun x => (hW x (W x)).2.1
    second := fun x => (hW x (W x)).2.2
    c := c
    charts := fun x => ⟨(hc x).1, (hc x).2.1, (hc x).2.2.1, (hc x).2.2.2.1⟩
    inputs := fun x => (hc x).2.2.2.2 }⟩

/-- The common parametrization through (20) for the complete pinned families. -/
theorem pinnedEllipticDescent (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    PinnedEllipticDescentStatement k Γ D K B E :=
  pinnedEllipticDescent_of (rootFamilyGeometry D K B Γ E) (rootFamilyCentralizers D K B Γ E)
    (pinnedRootFamily k Γ D K B E) (pinnedRootCovers k Γ D K B E)
    (rootFamilySelection D K B Γ E) (fun Λ => ellipticDescent.{u,0,0} D K B Γ E Λ)

end Langlands.Endoscopy.Weighted
