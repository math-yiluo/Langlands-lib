import Langlands.Stabilization.Local.WeightedPadic.RationalPhi
import Langlands.Stabilization.Local.Weighted.SpectralPhi

/-! # The rational weighted character map in a small Levi spectrum -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

/-- Replace the index of all presentations by the image of the class map.
Keep the orbit index, class space, twists and both transforms unchanged. -/
def smallSpectrum (L : SourceLevi X M) (S : Weighted.SpectralFrame M)
    {T V : Type} [AddCommGroup V] [Module ℂ V]
    (P : TemperedModel.{0,0,0,0,0,_,0,0} (latticeOrbits M S.e) (rationalPoints X.G)
      (TemperedOmega.{u} M) T V) : Weighted.LeviSpectrum L where
  toSpectralFrame := S
  I := Set.range P.rep
  T := T
  V := V
  P := {
    rep := Subtype.val
    twist := P.twist
    zero := P.zero
    add := P.add
    span := by
      refine top_unique (P.span.ge.trans (Submodule.span_mono ?_))
      rintro _ ⟨⟨τ, s⟩, rfl⟩
      exact ⟨(⟨P.rep τ, τ, rfl⟩, s), rfl⟩
    orbit := P.orbit
    commute := P.commute
    noFixed := P.noFixed
    tr := P.tr
    J := P.J }

/-- Agreement with the small-index formulation of the local spectral input. -/
def SpectrumComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M)
    (S : Weighted.SpectralFrame M) (A : Weighted.SpectralFrame X)
    (pull : RealTorus (Weighted.heightLattice A.n) →+ RealTorus (Weighted.heightLattice S.n))
    (J : RationalFamily.{u} X M (Weighted.heightLattice S.n))
    {T V : Type} [AddCommGroup V] [Module ℂ V]
    (P : TemperedModel.{0,0,0,0,0,_,0,0} (latticeOrbits M S.e) (rationalPoints X.G)
      (TemperedOmega.{u} M) T V),
    FullLattice (Weighted.heightLattice S.n) → FullLattice (Weighted.heightLattice A.n) →
    DualProjection (projectLinear L S.e A.e) pull → SpectralInput S.e J P →
    (∀ τ, CentralEquivariant (basedAmbient L A.e) pull (J τ)) →
    let Q := smallSpectrum L S P
    Q.Conditions ∧
    (∃! Φ, IsRationalPhi L S.e S.σ J Φ) ∧
    ∀ h : ∃! Φ, IsRationalPhi L S.e S.σ J Φ,
      (∀ f q, Q.Matches f q ↔ q = rationalPhiCompact L S.e S.σ J h f) ∧
      ∀ a, Q.phi a = rationalPhiCompact L S.e S.σ J h

end Langlands.Stabilization.Local.WeightedPadic
