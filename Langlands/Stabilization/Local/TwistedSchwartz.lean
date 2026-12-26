import Langlands.Stabilization.Local.TwistedLattice
import Langlands.Stabilization.Local.TwistedMap
import Langlands.Stabilization.Local.HeightChange
import Langlands.Stabilization.Local.EpsilonSchwartz

/-! # Schwartz representatives of the twisted local map in Levi torus coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe v z w

/-- Transfer the spectral properties of the two compact theta maps to the
geometric defect, with the same underlying test in both height systems. -/
def SpectralConclusion {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    {U : Type v} [AddCommGroup U] [Module ℝ U] {Λ : AddSubgroup U}
    (e : HeightImage M.α ≃+ Λ) (T : HeightChange (chart M) e) : Prop :=
  let O := ((chart M).reindex e).orb
  ∀ {X : SourceSpace F} {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    {Y : Type z} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
    (A : Coordinates M Y) (B : Coordinates X Z)
    (θO θE : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q),
    Epsilon.Realizes (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
      C.invariant.integral (C.E.integral C.stable) A.param (θO - θE) (epsilon C B) →
    ∀ {κ : Type v} (coroot : κ → U) (π : Set (O.compact.Q →ₗ[ℂ] ℂ)) (f : tests t B.P.value),
      HasSpectrum O coroot π (T.classes (θO f.val)) →
      HasSpectrum O coroot π (T.classes (θE f.val)) →
      HasSpectrum O coroot π (T.classes (epsilon C B f)) ∧
      HasSpectrum O coroot (Submodule.span ℂ π) (T.classes (epsilon C B f)) ∧
      ∃ φ : (twistedHeight M.α).ac,
        (sourceChart M).almost.classOf φ = epsilon C B f ∧
        EpsilonSchwartz.IsSchwartzRepresentative coroot O (Submodule.span ℂ π) L.L.regular
          (fun i => C.E.integral C.stable (M.tests.eval i) f.val -
            C.invariant.integral (M.tests.eval i) f.val) (T.test φ)

def TwistedSchwartzStatement : Prop :=
  TwistedLatticeStatement.{v} → ProjectedLatticeStatement.{0,v} →
  ReductiveRationalPointDensityStatement.{0} → QuotientStatement.{0,0} →
  Epsilon.HeightChangeStatement.{0,0,0,v,z,w} → EpsilonSchwartz.RealizedStatement.{v,0,0,z,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {Rr : RootRealization i R}
    {m : M.G ⟶ G} {δ : G ⟶ G} (V : LeviTorus Rr m δ (rationalPoints.mapEquiv M.α)),
    let H := projectedHeight M.G V.project
    ∃ e : HeightImage M.α ≃+ H.range,
      (∀ x : rationalPoints M.G,
        e ((twistedHeight M.α).height x) = H.rangeRestrict (Additive.ofMul x)) ∧
      Nonempty (HeightChange (chart M) e) ∧
      ∀ T : HeightChange (chart M) e, SpectralConclusion.{v,z,w} M e T

end Langlands.Stabilization.Local.Twisted
