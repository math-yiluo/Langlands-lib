import Langlands.Endoscopy.Classification.LocalPrincipalClasses
import Langlands.Endoscopy.Classification.OrderedDescent
import Langlands.Endoscopy.Classification.OrderedDeep
import Langlands.Representation.Jacquet.DeepCosets

/-! # Correspondence of measured classes on a strict coset -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open HarmonicAnalysis MeasureTheory PrincipalCuts
universe g

namespace Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)

/-- The measure and contraction hypotheses at one central translate. -/
def StrictCoset (K : OpenSubgroup H.toSubgroup) (z h : C.M) : Prop :=
  (measure L H).IsMulRightInvariant ∧ C.dm.IsMulRightInvariant ∧
    C.descent.StrictAt K (z * h)

/-- The allowed labels vanish off the two sets of contributing rational classes.
They agree on corresponding orbits when the Levi orbit meets the coset. -/
def CosetLabels (K : OpenSubgroup H.toSubgroup) (z h : C.M)
    (v : Orbit (L.acted H) 1 → ℂ) (w : Orbit C.leviGroup 1 → ℂ) : Prop :=
  let S := {m : C.M | m * h⁻¹ ∈ C.descent.level K}
  let F := fun m => C.chart.i (z * m)
  (∀ x, ¬ x.Intersects (F '' S) → v x = 0) ∧
    (∀ y, ¬ y.Intersects S → w y = 0) ∧
    (∀ x y, y.Intersects S → C.descent.Corresponds z h x y → v x = w y)

end Cut

/-- The same two labels evaluate all measured rows at this level and translate. -/
def OrderedStrictStatement : Prop :=
  Descent.StrictOrbitStatement.{g,g} →
  ∀ {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f)
    (hc : IsCompact {m : C.M | m.val ∈ T.K}) (n : ℕ) (h : C.M),
    C.StrictCoset T.K (b.val ^ n) h →
    letI := C.na
    letI := C.lc
    letI := C.lcM
    let F := T.imageCoset (Cut.measure L H) n h
    let φ := Jacquet.DeepLevel.coset C.dm T.preimage hc h
    ∃ (v : Orbit (L.acted H) 1 → ℂ) (w : Orbit C.leviGroup 1 → ℂ),
      C.CosetLabels T.K (b.val ^ n) h v w ∧
      (∀ R (A : Ambient H R), L.orbital R (SchwartzBruhat.extendZero H.isOpen F) = A.eval v) ∧
      (∀ R (A : OnLevi C R), C.leviGroup.orbital R φ = A.eval w)

end Langlands.Endoscopy.Classification.LocalGroup
