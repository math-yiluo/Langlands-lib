import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Replacing the fibers of a compact open additive subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory

universe y b

/-- Keep the image of `L` modulo the image of `C` and prescribe the `R`-coordinate. -/
def latticeWithFiber {Y : Type y} [AddCommGroup Y] {B : Type b} [AddCommGroup B]
    (C : B →+ Y) (R : Y →+ B) (L : AddSubgroup Y) (T : AddSubgroup B) : AddSubgroup Y :=
  (L ⊔ C.range) ⊓ T.comap R

/-- A change of fiber in split additive coordinates acts on volume by the
ratio between the volumes of the new and original fibers. -/
def LatticeFiberVolumeStatement : Prop :=
  ∀ {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Type b} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [SecondCountableTopology B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure Y) [μ.IsAddHaarMeasure] (ν : Measure B) [ν.IsAddHaarMeasure]
    (C : B →+ Y) (R : Y →+ B) (L : AddSubgroup Y) (T : AddSubgroup B),
    Continuous C → Continuous R → Function.LeftInverse R C →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) → IsOpen (T : Set B) → IsCompact (T : Set B) →
    let A := latticeWithFiber C R L T
    IsOpen (A : Set Y) ∧ IsCompact (A : Set Y) ∧
      μ.real (A : Set Y) * ν.real (L.comap C : Set B) = μ.real (L : Set Y) * ν.real (T : Set B)

end Langlands.Endoscopy.Tempered
