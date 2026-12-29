import Langlands.Stabilization.Local.Weighted.Expansions.InducedProjection
import Langlands.Stabilization.Local.Weighted.Expansions.PhiRestriction

/-! # Restriction of the weighted character map from inducing models -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory HarmonicAnalysis BaseChange Spectral WeightedPadic
open scoped Spectral

universe v r

namespace TwistAxes

variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (A : TwistAxes Λ) [TopologicalSpace A.D]

/-- Dual coordinates shared between the group and Levi calculations. -/
structure DualCoordinates where
  [tg : IsTopologicalGroup A.D]
  [haus : T2Space A.D]
  [lc : LocallyCompactSpace A.D]
  [td : TotallyDisconnectedSpace A.D]
  [sc : SecondCountableTopology A.D]
  [meas : MeasurableSpace A.D]
  [borel : BorelSpace A.D]
  [dualMeas : MeasurableSpace (PontryaginDual A.D)]
  [dualBorel : BorelSpace (PontryaginDual A.D)]
  μ : Measure A.D
  ν : Measure (PontryaginDual A.D)
  [haar : μ.IsHaarMeasure]
  [dualHaar : ν.IsHaarMeasure]
  dual : IsDualHaar μ ν
  volume : A.volume = μ.real (A.C : Set A.D)
  opened : IsOpen (A.C : Set A.D)
  compact : IsCompact (A.C : Set A.D)
  w : A.U → PontryaginDual A.D
  measurable : Measurable w
  parametrizes :
    let L := (dualLevel (⟨A.C, opened⟩ : OpenSubgroup A.D) : Set (PontryaginDual A.D))
    Set.range w = L ∧ ν.restrict L = ν L • A.du.map w
  phase : ∀ u, A.fibrePhase u = (w u A.d : ℂ)⁻¹

variable (d : A.DualCoordinates)
  (G H : Type) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  [LocallyCompactSpace G] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]

/-- A family on the ambient group and its compact twists, with the
identifications on the common model used in III.2.6. -/
structure InducingModel where
  [nonarch : NonarchimedeanGroup H]
  [scG : SecondCountableTopology G]
  [scH : SecondCountableTopology H]
  [measG : MeasurableSpace G]
  [measH : MeasurableSpace H]
  [borelG : BorelSpace G]
  [borelH : BorelSpace H]
  θ : G ≃* G
  T : TwistExtension θ H A.D
  untwists : T.Untwists
  point : A.d = T.q T.t
  dg : Measure G
  dh : Measure H
  [haarG : dg.IsHaarMeasure]
  [haarH : dh.IsHaarMeasure]
  [right : dh.IsMulRightInvariant]
  volume : @LevelVolume G H A.D _ _ measG measH d.meas T.i T.q dg dh d.μ
  V : Type v
  [add : AddCommGroup V]
  [module : Module ℂ V]
  P : InducedAction Λ H V
  hr : ∀ t, IsAdmissible ((P.ρ t).comp T.i)
  B : RealTorus Λ → Module.End ℂ V
  central : ∃ Z : OpenSubgroup (Subgroup.center H), ∀ z ∈ Z, ∀ t v, P.ρ t z.val v = v
  M : ∀ χ : A.Character, Continuous χ → A.Transport.{v,r} T.q d.w P B χ
  cont : ∀ χ h f, Continuous (fun t => (M χ h).action.weightedCharacter dh (M χ h).weight t f)

namespace InducingModel

variable {A d G H} (Y : A.InducingModel.{v,r} d G H)

def source (g : SchwartzBruhat G) (q : A.Q) : ℂ := by
  letI := Y.measG
  letI := Y.borelG
  letI := Y.add
  letI := Y.module
  letI := Y.haarG
  exact twistedDistribution Y.dg ((Y.P.ρ (A.lift q)).comp Y.T.i) (Y.hr (A.lift q))
    ((Y.P.ρ (A.lift q) Y.T.t).comp ((Y.P.origin (A.lift q)).comp (Y.B (A.lift q)))) g

def target (f : SchwartzBruhat H) (χ : A.Character) (t : RealTorus Λ) : ℂ := by
  letI := Y.measH
  letI := Y.borelH
  letI := Y.add
  letI := Y.module
  letI := Y.haarH
  exact A.transportTrace Y.dh Y.M f χ t

end InducingModel
end TwistAxes

set_option maxHeartbeats 1600000 in
/-- The geometric restriction maps, together with representations of the
compact weighted and Levi spectra by transported models. -/
structure InducingSquare (X H : PhiCoordinates) where
  test : SchwartzBruhat H.G →ₗ[ℂ] SchwartzBruhat X.G
  levi : H.O.compact.Q →ₗ[ℂ] X.O.compact.Q
  pull : H.C.ac →ₗ[ℂ] X.C.ac
  res : H.O.almost.Q →ₗ[ℂ] X.O.almost.Q
  embed : X.Λ ↪ H.Λ
  compact : ∀ f, pull (H.C.includeTest f) = X.C.includeTest (test f)
  slice : ∀ x f, X.C.slice (X.p x) (pull f) = test (H.C.slice (H.p (embed x)) f)
  component : ∀ x q, X.O.component x (res q) = levi (H.O.component (embed x) q)
  axes : TwistAxes H.Λ
  modelMeasure : axes.dt = H.σ
  quotient : axes.Q ≃ᵐ RealTorus X.Λ
  sourceMeasure : MeasurePreserving quotient axes.dq X.σ
  [top : TopologicalSpace axes.D]
  dual : axes.DualCoordinates
  vertical : ∀ x u, (dual.w u axes.d : ℂ)⁻¹ = phase (-(embed x)) (axes.vertical u)
  twists : X.I → ∀ χ : axes.Character, Continuous χ → H.I
  ambient : X.I → axes.InducingModel.{v,r} dual X.G H.G
  lower : X.I → axes.InducingModel.{v,r} dual X.M H.M
  test_apply : ∀ i f g, test f g = f ((ambient i).T.j g)
  weighted_source : ∀ i x f q, phase (-x) (quotient q) * X.S.weighted i (quotient q) (test f) =
    phase (-(embed x)) (axes.lift q) * (ambient i).source (test f) q
  weighted_target : ∀ i χ h t f, H.S.weighted (twists i χ h) t f = (ambient i).target f χ t
  trace_model : ∀ i a, ∃ (f : SchwartzBruhat H.M) (g : SchwartzBruhat X.M),
    H.O.compact.classOf f = a ∧ X.O.compact.classOf g = levi a ∧
    (∀ y, g y = f ((lower i).T.j y)) ∧
    (∀ x q, phase (-x) (quotient q) * X.S.trace i (quotient q) (levi a) =
      phase (-(embed x)) (axes.lift q) * (lower i).source g q) ∧
    ∀ χ h t, H.S.trace (twists i χ h) t a = (lower i).target f χ t

attribute [instance] InducingSquare.top

/-- MW III.2.6 for almost compact and compact tests in height coordinates.
Only continuous compact characters need spectral indices in the ambient group. -/
def InducingSquareStatement : Prop :=
  ∀ (X H : PhiCoordinates) (R : InducingSquare.{v,r} X H),
    FullLattice X.Λ → FullLattice H.Λ → X.S.TraceSeparates →
    (∀ f, X.φ (R.pull f) = R.res (H.φ f)) ∧
    ∀ f, X.φ (X.C.includeTest (R.test f)) = R.res (H.φ (H.C.includeTest f))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InducingSquareStatement
