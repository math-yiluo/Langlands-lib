import Langlands.Endoscopy.MW.KLeviLift
import Langlands.Endoscopy.MW.TwistedFrame

/-! # The twisted K-space on the supported real Levi components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K)

/-- A K-space with the given components, induced from coherent ambient corrections. -/
structure InducedSpace (B : ∀ i, L.Cover i) where
  frame : TwistedFrame (fun i => (B i).component) (fun i => (L.part i).origin.actM)
  comparison : ∀ i j, L.Comparison i j
  group_eq : ∀ i j, (comparison i j).e = frame.f.ψ i j
  shift_eq : ∀ i j, (comparison i j).s = frame.maps.shift i j
  descent : ∀ i j, (comparison i j).Descent (fun σ => (B i).component.project (frame.f.u i j σ))
  compose : ∀ i j k, (comparison i k).g =
    (comparison i j).g * (K.frame.ψ i.val j.val).toFun (𝟙 _) (comparison j k).g

namespace InducedSpace
variable {L} {B D : ∀ i, L.Cover i} (R : L.InducedSpace B) (S : L.InducedSpace D)

/-- The resulting space has the support as index type and the chosen Levi actions. -/
def toKSpace : KSpace :=
  R.frame.toKSpace L.nonempty.to_subtype (by let := K.family.finite; infer_instance)

/-- Correcting points obtained by comparing the chosen maps into `b`. -/
def FromBase {b : L.support} (C : ∀ i, L.LiftedComparison b i (B b)) : Prop :=
  ∀ i j, (C i).g * (K.frame.ψ b.val i.val).toFun (𝟙 _) (R.comparison i j).g = (C j).g

/-- Simultaneous inner change of the maps and projected cocycles with the
composition identity on triples. The covers themselves may differ. -/
def Change (m : ∀ i (_j : L.support), L.Geo i) : Prop :=
  (∀ i j, (R.comparison i j).Change (S.comparison i j)
    (fun σ => (B i).component.project (R.frame.f.u i j σ))
    (fun σ => (D i).component.project (S.frame.f.u i j σ)) (m i j)) ∧
  ∀ i j k, m i k = m i j * (R.comparison i j).e.toFun (𝟙 _) (m j k)

end InducedSpace
end KLeviSpace

/-- Existence on exactly the supported components, realization from any base
and coherent independence of choices on the Levi groups and twisted spaces. -/
def KLeviAssemblyStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K),
    (∃ B, Nonempty (L.InducedSpace B)) ∧
    (∀ (B : ∀ i, L.Cover i) (b : L.support) (C : ∀ i, L.LiftedComparison b i (B b)),
      ∃ R : L.InducedSpace B, R.FromBase C) ∧
    ∀ (B D : ∀ i, L.Cover i) (R : L.InducedSpace B) (S : L.InducedSpace D),
      ∃! m, R.Change S m

end Langlands.Endoscopy.MW
