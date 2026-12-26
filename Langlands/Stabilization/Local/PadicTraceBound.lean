import Langlands.Stabilization.Local.TwistedMap
import Langlands.Stabilization.Local.Schwartz.Coefficient
import Langlands.Representation.Hecke.FiniteRankAction

/-! # Uniformity in the imaginary twist in MW X.7.3 (6) and (8) -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.PadicTraceBound

open GroupScheme Endoscopy.SimultaneousTransfer Weighted BaseChange HarmonicAnalysis
open Langlands.Stabilization.Local.Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}

/-- Smooth vectors with their invariant inner product. The twist is
unitary and the resulting character descends to the orbital quotient. -/
structure Unitary (M : SourceSpace F) where
  V : Type u
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  ρ : Representation ℂ (rationalPoints M.G) V
  admissible : IsAdmissible ρ
  isometry : ∀ g v, ‖ρ g v‖ = ‖v‖
  A : V ≃ₗᵢ[ℂ] V
  cov : ∀ g v, ρ (rationalPoints.map M.α.hom g) (A v) = (M.D.ω g : ℂ) • A (ρ g v)
  descends : M.tests.kernel ≤
    LinearMap.ker (twistedDistribution M.D.dg ρ admissible A.toLinearEquiv.toLinearMap)

attribute [instance] Unitary.norm Unitary.inner

namespace Unitary
variable (π : Unitary M)

def dim (K : OpenSubgroup (rationalPoints M.G)) : ℕ :=
  Module.finrank ℂ (fixedVectors π.ρ K.toSubgroup)

def trace : M.tests.Q →ₗ[ℂ] ℂ :=
  M.tests.kernel.liftQ
    (twistedDistribution M.D.dg π.ρ π.admissible π.A.toLinearEquiv.toLinearMap) π.descends

def compact (φ : SchwartzBruhat (rationalPoints M.G)) (t : RealTorus (HeightImage M.α)) : ℂ :=
  imaginaryTrace (twistedHeight M.α).linear (twistedHeight M.α).loc (twistedHeight M.α).origin
    M.D.dg π.ρ π.admissible π.A.toLinearEquiv.toLinearMap t φ

def coefficients (q : (sourceChart M).almost.Q) (x : HeightImage M.α) : ℝ :=
  ‖Schwartz.classCoefficient (sourceChart M) π.trace q x‖

def almost (q : (sourceChart M).almost.Q) : RealTorus (HeightImage M.α) → ℂ :=
  Schwartz.classSpectralFunction (sourceChart M) π.trace q

end Unitary

/-- The compact test estimate uses one compact open subgroup for the
whole family. For epsilon, require finiteness of the absolute height
coefficient sequences and absolute summability for each representation. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type} [TopologicalSpace Z] (B : Twisted.Coordinates G Z)
    (laws : DescentLaws.{0}) (f : Twisted.tests t B.P.value),
    (∃ (φ : SchwartzBruhat (rationalPoints M.G)) (K : OpenSubgroup (rationalPoints M.G)),
      M.tests.classOf φ = L.constant laws f.val ∧ IsCompact (K : Set (rationalPoints M.G)) ∧
      φ ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup ∧
      ∀ (π : Unitary.{u} M) (s : RealTorus (HeightImage M.α)),
        ‖π.compact φ s‖ ≤ (π.dim K : ℝ) * ∫ x, ‖φ x‖ ∂M.D.dg) ∧
    (let q := Twisted.epsilon C B f
     ∀ Ω : Set (Unitary.{u} M),
       (∀ π ∈ Ω, Summable (π.coefficients q)) →
       ((fun π : Unitary.{u} M => π.coefficients q) '' Ω).Finite →
       ∃ c : ℝ, 0 ≤ c ∧ ∀ π ∈ Ω, ∀ s, ‖π.almost q s‖ ≤ c)

end Langlands.Stabilization.Local.PadicTraceBound
