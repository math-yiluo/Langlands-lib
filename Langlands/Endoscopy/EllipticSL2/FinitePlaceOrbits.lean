import Langlands.Endoscopy.EllipticSL2.FinitePlaceTransfer
import Langlands.Endoscopy.EllipticSL2.PadicComparison

/-! # Reading p-adic elliptic orbital sums in three presentations -/

noncomputable section
open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2.FiniteSheets
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  LocalFieldTopology.totallyDisconnectedSpace
private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier
private local instance : MeasurableSpace (SL(2, F.Carrier)) := borel _
private local instance : BorelSpace (SL(2, F.Carrier)) := ⟨rfl⟩
private local instance (d : F.Carrier) : MeasurableSpace (Torus d) := borel _

variable {d : F.Carrier}

/-- Quotients for the two rational classes at every regular point, with the
group and torus measures fixed by the transfer normalization. -/
structure Orbits (N : Normalization F d) where
  u : F.Carrierˣ
  nonNorm : u ∉ normSubgroup d
  m : RegularMeasures d u
  compatible : ∀ z hz, CompatibleOrbits N.dg N.dt (m z hz)

variable [Fact (¬ IsSquare d)] (N : Normalization F d)

theorem orbits_nonempty : Nonempty (Orbits N) := by
  obtain ⟨u,hu,m,hm,_⟩ := N.exists_orbits
  exact ⟨⟨u,hu,m,hm⟩⟩

/-- Character and splitting data for the classical presentation. -/
structure Auxiliary (F : PadicField.{0} p) (d : F.Carrier) [Fact (¬ IsSquare d)] where
  ρ : (Extension d)ˣ →* ℂˣ
  continuous : Continuous ρ
  χ : (Extension d)ˣ →* ℂˣ
  θ : Torus d →* ℂˣ
  s : F.Carrierˣ
  isChi : IsChi d χ
  cancel : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1

/-- A point above `w` in the ordinary, root-cover or auxiliary presentation. -/
inductive Sheet (F : PadicField.{0} p) {d : F.Carrier} [Fact (¬ IsSquare d)] (w : Torus d)
  | ordinary
  | root (x : rootCover d) (hproj : rootProjection d x = w)
  | auxiliary (A : Auxiliary F d) (y : (Extension d)ˣ) (hproj : hilbertMap d y = w)

namespace Sheet
variable {w : Torus d}

def weight : Sheet F w → ℂˣ
  | .ordinary => 1
  | .root x _ => liftSign (localStatement.1 F.Carrier d).1 x
  | .auxiliary A y _ => A.ρ y

def read (g : Target F d) : Sheet F w → ℂ
  | .ordinary => g w
  | .root x _ => (genuineTestsEquiv (localStatement.1 F.Carrier d).1 g).val.val x
  | .auxiliary A y _ =>
      (auxiliaryTestsEquiv (auxiliaryCharacter_isLocallyConstant A.continuous) g).val.val y

theorem read_eq (g : Target F d) (s : Sheet F w) : read g s = g w * (weight s : ℂ) := by
  cases s with
  | ordinary => simp [read, weight]
  | root x h =>
    change g (rootProjection d x) * _ = _
    rw [h]
    rfl
  | auxiliary A y h =>
    change g (hilbertMap d y) * _ = _
    rw [h]
    rfl

def orbital {N : Normalization F d} (O : Orbits N) (f : Source F)
    (hw : w.val.val.im ≠ 0) : Sheet F w → ℂ
  | .ordinary => normWeight d (N.t : F.Carrier) * orbitSum (O.m w hw) f
      (factor (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d N.ψ) w)
  | .root x _ => rootOrbitSum (O.m w hw) f (residueNormalizedAbsoluteValue F.Carrier)
      (padicLambda d N.ψ) N.t x
  | .auxiliary A y _ => auxiliaryOrbitSum (O.m w hw) f (residueNormalizedAbsoluteValue F.Carrier)
      (padicLambda d N.ψ) N.t A.ρ A.χ A.θ A.s y

variable {N}

theorem orbital_eq_read (O : Orbits N) (f : Source F) (hw : w.val.val.im ≠ 0) (s : Sheet F w) :
    orbital O f hw s = read (N.transfer f) s := by
  let _ := N.haarGroup
  cases s with
  | ordinary =>
    exact ((transfers_iff_eq_padicTransfer N.ψ N.dg N.dt N.t O.nonNorm O.compatible f
      (N.transfer f)).mpr rfl w hw).symm
  | root x h =>
    exact ((transfersRoot_iff_eq_padicTransfer N.ψ N.dg N.dt N.t O.nonNorm O.compatible f
      (N.transfer f)).mpr rfl w hw x h).symm
  | auxiliary A y h =>
    have he := (transfersAuxiliary_iff_eq_padicTransfer N.ψ N.dg N.dt N.t O.nonNorm O.compatible f
      (N.transfer f) A.ρ A.χ A.θ A.s A.isChi A.cancel).mpr rfl w hw y h
    rw [auxiliaryComparison_lift] at he
    exact he.symm

theorem orbital_eq (O : Orbits N) (f : Source F) (hw : w.val.val.im ≠ 0) (s : Sheet F w) :
    orbital O f hw s = N.transfer f w * (weight s : ℂ) := by
  rw [orbital_eq_read, read_eq]

theorem auxiliary_eq_root (O : Orbits N) (f : Source F) (hw : w.val.val.im ≠ 0)
    (A : Auxiliary F d) (x : auxiliaryPullback d) (hx : rootProjection d x.val.2 = w) :
    orbital O f hw (.auxiliary A x.val.1 (x.property.trans hx)) =
      orbital O f hw (.root x.val.2 hx) *
        (auxiliaryMu A.ρ (localStatement.1 F.Carrier d).1 x : ℂ) :=
  auxiliaryOrbitSum_eq _ _ _ _ _ _ _ _ _ (localStatement.1 F.Carrier d).1 A.isChi A.cancel x

end Sheet
end Langlands.Endoscopy.EllipticSL2.FiniteSheets
