import Langlands.Stabilization.Local.TwistedDimension
import Langlands.Stabilization.Local.TwistedExterior
import Langlands.Stabilization.Local.TwistedSchwartz

/-! # A single linear lift for the geometric and spectral identities -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Langlands.Stabilization.Local.Weighted EndoscopicSpectrum
open HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe v z w r

/-- The comparison of local expansions, with the openness condition on
the ordinary orbital integrals independent of their nonzero rescalings. -/
structure GermComparison {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    {Y : Type z} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
    (A : Coordinates M Y) (B : Coordinates X Z) where
  E : Set Y
  regular : ∀ i ∈ L.L.regular, A.index i ∈ E
  nonzero : ∀ f : M.tests.Q, IsOpen {i : Regular M.α | M.tests.eval i f ≠ 0}
  germs : ∀ y, Epsilon.GermData.{0,0,z,w,r} M.tests X.tests A.index y E B.index
    (exceptional t B.P.value) C.invariant.integral (C.E.integral C.stable)

/-- Spectral conclusions for the *same* lift over every realization of
the split torus of the given Levi. -/
def UniformSpectrum {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {D : N → LeviChart.{0,0,0}} (S : LinkData C D)
    {Z : Type w} [TopologicalSpace Z] (B : Coordinates X Z)
    (u : tests t B.P.value →ₗ[ℂ] (twistedHeight M.α).ac) : Prop :=
  ∀ {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ X.G}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {Rr : RootRealization i R}
    (V : LeviTorus Rr (L.L.levi ≫ L.L.incl) (adjointAt X.α L.L.z).hom
      (rationalPoints.mapEquiv M.α)),
    let H := projectedHeight M.G V.project
    ∃ e : HeightImage M.α ≃+ H.range,
      (∀ x : rationalPoints M.G,
        e ((twistedHeight M.α).height x) = H.rangeRestrict (Additive.ofMul x)) ∧
      Nonempty (HeightChange (chart M) e) ∧
      ∀ T : HeightChange (chart M) e,
      let O := ((chart M).reindex e).orb
      ∀ {κ : Type v} (coroot : κ → Rr.subtorusSpace V.f)
        (π : Set (O.compact.Q →ₗ[ℂ] ℂ)) (f : tests t B.P.value),
        HasSpectrum O coroot π (T.classes (S.ordinaryTheta f.val)) →
        HasSpectrum O coroot π (T.classes (S.endoscopicTheta f.val)) →
        HasSpectrum O coroot (Submodule.span ℂ π) (T.classes (epsilon C B f)) ∧
        EpsilonSchwartz.IsSchwartzRepresentative coroot O (Submodule.span ℂ π) L.L.regular
          (fun i => C.E.integral C.stable (M.tests.eval i) f.val -
            C.invariant.integral (M.tests.eval i) f.val) (T.test (u f))

def TwistedConstructionStatement : Prop :=
  TwistedLinksStatement → TwistedExteriorStatement.{z,w} → TwistedDimensionStatement.{z} →
  TwistedMapStatement.{z,w,r} → TwistedSupportStatement.{z} → TwistedSupportStatement.{w} →
  Epsilon.EpsilonPatchStatement.{0,0,0,z} → Epsilon.EpsilonEvaluationStatement.{0,0,0,z} →
  TwistedSchwartzStatement.{v,z,w} → TwistedLatticeStatement.{v} →
  ProjectedLatticeStatement.{0,v} → Epsilon.HeightChangeStatement.{0,0,0,v,z,w} →
  EpsilonSchwartz.RealizedStatement.{v,0,0,z,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {D : N → LeviChart.{0,0,0}} (S : LinkData C D), CompactControl S →
    ∀ {Y : Type z} [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T2Space Y]
      {Z : Type w} [TopologicalSpace Z] [ZeroDimensionalSpace Z] [T2Space Z]
      (A : Coordinates M Y) (B : Coordinates X Z),
    (Special t → SeparatesTheta X B.P.value) → GermComparison.{z,w,r} C A B →
    (∀ f : X.tests.Q, f ∈ tests t B.P.value ↔ Admissible t f) ∧
    Epsilon.Realizes (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
      C.invariant.integral (C.E.integral C.stable) A.param
      (S.ordinaryTheta - S.endoscopicTheta) (epsilon C B) ∧
    (∀ δ ∈ sourceGeom M,
      Function.HasFiniteSupport (fun a => δ.comp ((sourceChart M).component a)) ∧
      ∀ f : tests t B.P.value,
        (∑ᶠ a, δ.comp ((sourceChart M).component a)) (epsilon C B f) =
          C.E.integral C.stable δ f.val - C.invariant.integral δ f.val) ∧
    ∃ u : tests t B.P.value →ₗ[ℂ] (twistedHeight M.α).ac,
      (∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B f ∧
        ∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup (u f).val) ∧
      UniformSpectrum.{v,w} S B u

end Langlands.Stabilization.Local.Twisted
