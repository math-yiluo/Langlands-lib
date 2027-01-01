import Langlands.Stabilization.Descent.UnitaryCentralizer
import Langlands.Stabilization.Descent.UnitaryParameters
import Langlands.Stabilization.Descent.PlaceDescent
import Langlands.Stabilization.Descent.DescentRepresentatives

/-! # The rational unitary descent pair and its local profile -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open Global GroupScheme TwistedElliptic TwistedElliptic.Centralizer PrenormParameters
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

set_option backward.isDefEq.respectTransparency false

namespace UnitaryOrbit.Chart

variable (C : Chart)

/-- The actual inclusion of the stable centralizer at the rational identity. -/
abbrev inclusion : C.Inclusion :=
  letI := C.hG.isAffineHom
  letI := C.hG.smooth
  letI : IsClosedImmersion (stableι C.hG C.θ 1).hom.hom.left := (stableCentralizer C.hG C.θ 1).1
  letI : Mono (stableι C.hG C.θ 1).hom.hom := Over.mono_of_mono_left _
  PlaceDescent.globalInclusion (stableι C.hG C.θ 1)

/-- A rational semisimple point and a transporter to the prescribed geometric
point, giving exactly the prescribed positive pair. -/
def rationalPairs {A : MW.Frame C.L} (q : Geom C.L.group) (p : MW.Parameter A C.D) :
    Set (MW.Semisimple C.θ × Geom C.L.group) :=
  {d | C.D.translate d.2 (geometricPoint d.1.val) = q ∧ Readout d.1 d.2 p}

/-- Allowed local coordinates of the twisted endpoint, in the original chart. -/
abbrev Levels := ∀ v : Place ℚ, Set (PlaceDescent.points C.G v)

/-- Localize the same inclusion at every completion. Test the local endpoint
against the level set before passing to double classes. -/
def places (U : C.Levels) : DescentPlaces ℚ :=
  letI := C.hG.isAffineHom
  letI := C.hG.smooth
  letI : IsClosedImmersion (stableι C.hG C.θ 1).hom.hom.left := (stableCentralizer C.hG C.θ 1).1
  letI : Mono (stableι C.hG C.θ 1).hom.hom := Over.mono_of_mono_left _
  { Γ := Gal ℚ
    I := Geom C.I
    G := Geom C.G
    D := C.inclusion
    Δ := PlaceDescent.galois
    J := PlaceDescent.points C.I
    H := PlaceDescent.points C.G
    actJ := fun v => NumberFieldHasseKernel.closurePointsAction C.I (PlaceDescent.completion v)
    actH := fun v => NumberFieldHasseKernel.closurePointsAction C.G (PlaceDescent.completion v)
    E := PlaceDescent.localInclusion (stableι C.hG C.θ 1)
    r := PlaceDescent.restriction (stableι C.hG C.θ 1)
    K := fun v => {y | y.val⁻¹ * PlaceDescent.localMap C.θ.hom v y.val ∈ U v} }

end UnitaryOrbit.Chart

open UnitaryOrbit

/-- The change of base point of VII.8.4, with the actual rational identity as
base point and the specified ordinary readout as parameter. -/
def UnitaryDescentStatement : Prop :=
  ∀ (C : Chart) (A : MW.Frame C.L) (x : Geom C.L.group) (p : MW.Parameter A C.D),
    Readout (unitaryPoint C) x p →
    let D := C.inclusion
    let S := C.rationalPairs (C.q x) p
    (unitaryPoint C, x) ∈ S ∧
    ∃ e : D.Y ≃ S, (e D.base).val = (unitaryPoint C, x) ∧
      ∀ y : D.Y, geometricPoint (e y).val.1.val = endpoint C.θ 1 y.val ∧
        (e y).val.2 = x * geomIso C.D.groupIso y.val ∧
        (C.returns y.val ↔ D.doubleClass y = D.doubleClass D.base)

/-- The base class supplies a global lift of the indicated local tuple for
all sufficiently large sets of places. Relevance is a separate local test. -/
def UnitaryProfileStatement : Prop :=
  ∀ (C : Chart) (U : C.Levels), (∀ᶠ v in cofinite, 1 ∈ U v) →
    let P := C.places U
    let b := P.D.base
    P.D.invClass b ∈ P.D.kernelSet ∧
    (∀ v, (P.r v).localize b = (P.E v).base ∧
      (P.r v).locI (P.D.invClass b) = (P.E v).invClass (P.E v).base) ∧
    ∀ᶠ V : Finset (Place ℚ) in atTop,
      b ∈ P.fibre V (P.profile V b) ∧
      (∀ R, P.Represents V R → ∃! d : R, C.returns d.val.val ∧
        d.val ∈ P.fibre V (P.profile V b)) ∧
      ∀ B : ∀ v, Set (P.Local v), P.GoodAway V B →
        (P.Relevant B b ↔ P.RelevantAt V B (P.profile V b))

end Langlands.Stabilization.Descent
