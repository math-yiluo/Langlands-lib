import Langlands.Endoscopy.MW.KLeviAssembly
import Langlands.Stabilization.Local.WeightedReal.KRealComponent
import Langlands.Stabilization.Local.WeightedReal.RealEquisingular

/-! # Equisingular geometric distributions on a real K-Levi space -/

noncomputable section

open Langlands Langlands.Endoscopy Langlands.GroupScheme
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped CategoryTheory.MonObj TensorProduct SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Local.WeightedReal

variable {K : MW.KSpace} {L : MW.KLeviSpace K} {B : ∀ i, L.Cover i}
  (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace)

/-- Rational semisimple representatives with equal neutral centralizers in
the Levi and the ambient component throughout their rational orbit. -/
abbrev kEquiIndex (L : MW.KLeviSpace K) :=
  Σ i : L.support, {s // realEquisingular (L.part i) s}

/-- A rational Levi orbit in the disjoint union of supported components. -/
def kEquiOrbit (s : kEquiIndex L) : Set R.toKSpace.points :=
  {x | ∃ y ∈ realOrbit (L.part s.1).origin.actM s.2.val, x = ⟨s.1, y⟩}

/-- The sum of the geometric spaces over the equisingular rational classes. -/
abbrev kEquiGeom := kGeomFamily C (kEquiOrbit R)

/-- The corresponding sum formed solely in the component `i`. -/
def kEquiPart (i : L.support) : Submodule ℂ ((C i).orbital.Q →L[ℂ] ℂ) :=
  ⨆ s : {s // realEquisingular (L.part i) s},
    (C i).geomOver (realOrbit (L.part i).origin.actM s.val)

/-- Read each component of the distribution in the common dual Haar coordinate. -/
def kEquiCoordinates : kEquiGeom R C ⊗[ℂ] DualMes C →ₗ[ℂ]
    (∀ i : L.support, (C i).orbital.Q →L[ℂ] ℂ) :=
  (dual C).toLinearMap.comp
    ((kEquiGeom R C).subtype.comp (distCoord C ↥(kEquiGeom R C)).toLinearMap)

/-- Component decomposition of the distribution space in MW V.1.10 and
the pairing on Levi tests extended by zero, with the dual measure contracted. -/
def KRealEquisingularStatement : Prop :=
  ∀ (K : MW.KSpace) (L : MW.KLeviSpace K) (B : ∀ i, L.Cover i)
      (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace),
    kEquiGeom R C ≤ geometric C ∧
    Function.Injective (kEquiCoordinates R C) ∧
    (∀ d : ∀ i : L.support, (C i).orbital.Q →L[ℂ] ℂ,
      d ∈ LinearMap.range (kEquiCoordinates R C) ↔ ∀ i, d i ∈ kEquiPart R C i) ∧
    ∀ (δ : kEquiGeom R C ⊗[ℂ] DualMes C) (i : L.support) (f : kComponentTests C i),
      (distCoord C ↥(kEquiGeom R C) δ).val (testCoord C _ (kExtendTest C i f)) =
        kEquiCoordinates R C δ i (kComponentTestCoord C i f)

#check KRealEquisingularStatement

end Langlands.Stabilization.Local.WeightedReal
