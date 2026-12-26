import Langlands.Stabilization.Local.Weighted.Endoscopic
import Langlands.Endoscopy.GeometricTransfer.Transpose

/-! # Levi transfers with support over one ambient-regular parameter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : LeviTransfers L}

/-- The same parameter on the source Levi and on each target, read downstairs
on the auxiliary spaces. Only fibres over ambient-regular points need be finite
unions of rational orbits. -/
structure RegularFibres (E : LeviTransfers L) where
  T : Type
  [topology : TopologicalSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  [hausdorff : T2Space T]
  source : OrbitParameter M.α T
  target : ∀ i, StableParameter (E.levi i).Y.E T
  matching : ∀ i (q : (E.levi i).pair.N.rows (E.levi i).Y.E) (r : Regular M.α),
    r.val ∈ (E.levi i).pair.N.locus (E.levi i).Y.E q.val →
    source.value r.val = (target i).value ((E.levi i).Y.E.project q.val.val)
  finite : ∀ i (p : L.L.regular), FiniteOrbits (rationalTwist (E.levi i).Y.θ)
    ((target i).value ⁻¹' {source.value p.val.val})

attribute [instance] RegularFibres.topology RegularFibres.zeroDim RegularFibres.hausdorff

namespace RegularFibres

variable (P : RegularFibres E)

def «over» (i : E.Idx) (p : L.L.regular) : Submodule ℂ (Dist (E.levi i).Y.tests) :=
  (stableTests (E.levi i).Y.s (P.target i)).supported {P.source.value p.val.val}

def good (i : E.Idx) : Set (stableGeom (E.levi i).Y) :=
  {v | ∃ p : L.L.regular, v.val ∈ P.over i p}

end RegularFibres

/-- The regular support reduction used at the start of III.2.9 and after
its equation (2). The source distribution may be any distribution on a
single such parameter fibre. -/
def RegularFibresStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (E : LeviTransfers L) (P : RegularFibres E) (_ : DescentLaws.{0}),
    Function.Injective (LinearMap.pi fun i => (E.levi i).transfer) ∧
    (∀ i, (sourceTests M.d P.source).Respects (stableTests (E.levi i).Y.s (P.target i))
      (E.levi i).transfer) ∧
    (∀ (p : L.L.regular) (v : Dist M.tests),
      v ∈ (sourceTests M.d P.source).supported {P.source.value p.val.val} →
      ∃ d : E.inputs, (∀ i, (d i).val ∈ P.over i p) ∧ E.transfer d = v) ∧
    regularGeom L ≤ Submodule.span ℂ {v | ∃ i, ∃ d : stableGeom (E.levi i).Y, d ∈ P.good i ∧
      (E.levi i).transfer.dualMap d.val = v}

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RegularFibresStatement
