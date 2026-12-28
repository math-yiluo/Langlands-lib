import Langlands.Stabilization.Local.WeightedPadic.RationalModel
import Langlands.Stabilization.Local.WeightedPadic.SpectrumComparison

/-! # The rational p-adic weighted character and the map to almost compact classes -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u r

namespace Rational

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {R : Finset B} {b : Submodule ℝ B}
  (S : Weighted.SpectralFrame M) (C : RationalChambers L S.e R b)

/-- A single choice of ambient chambers for the inducing orbits. -/
def Compatible : Prop :=
  ∃ O : TraceOrbits.{u} S.e, ∀ j, Nonempty (DescentGeometry C (O.source j).Q (O.source j).d)

/-- Simultaneous solution of the trace construction and the height identities. -/
structure Solution where
  J : RationalFamily.{u} X M (Weighted.heightLattice S.n)
  weighted : C.IsWeightedFamily J
  weightedCharacterPhiAc : PhiMap X M
  represents : IsRationalPhi L S.e S.σ J weightedCharacterPhiAc

namespace Solution

variable {S C} (H : Solution.{u} S C)

/-- Fourier coefficient of the weighted trace on a compact test. -/
def weightedCharacter (τ : TemperedOmega.{u} M) (y : Weighted.HeightImage M.α)
    (f : SchwartzBruhat (rationalPoints X.G)) : ℂ := rationalCoefficient S.e S.σ H.J τ y f

/-- Extension at a Levi height by the corresponding single ambient slice. -/
def weightedCharacterAc (τ : TemperedOmega.{u} M) (y : Weighted.HeightImage M.α)
    (f : (Weighted.twistedHeight X.α).ac) : ℂ :=
  H.weightedCharacter τ y ((Weighted.twistedHeight X.α).slice (Weighted.leviHeight L.L y) f)

/-- The linear map from compact smooth tests to almost compact orbital classes. -/
def weightedCharacterPhi : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] (Weighted.sourceChart M).almost.Q :=
  H.weightedCharacterPhiAc.comp (Weighted.twistedHeight X.α).includeTest

/-- Trace and Fourier laws on the original lattices and comparison with the small spectrum. -/
def Laws : Prop :=
  RationalChambers.CharacterLaws.{u,0,0} L S.e H.J ∧
  (∀ τ y f, H.weightedCharacterAc τ y ((Weighted.twistedHeight X.α).includeTest f) =
    H.weightedCharacter τ y f) ∧
  (∀ f φ, (Weighted.sourceChart M).almost.classOf φ = H.weightedCharacterPhiAc f →
    ∀ τ y, τ.trace ((Weighted.twistedHeight M.α).slice y φ) = H.weightedCharacterAc τ y f) ∧
  (∀ Ψ, IsCompactPhi S.e S.σ H.J Ψ ↔ Ψ = H.weightedCharacterPhi) ∧
  (∃! Φ, IsRationalPhi L S.e S.σ H.J Φ) ∧
  (∀ h : ∃! Φ, IsRationalPhi L S.e S.σ H.J Φ,
    rationalPhi L S.e S.σ H.J h = H.weightedCharacterPhiAc ∧ RationalPhiLaws L S.e S.σ H.J h) ∧
  ∃ (O : TraceOrbits.{u} S.e) (P : RationalModel X O),
    (∀ j, Nonempty (DescentGeometry C (O.source j).Q (O.source j).d)) ∧
    IsRationalModel O H.J P ∧ SpectralInput S.e H.J P ∧
    let Q := smallSpectrum L S P
    Q.Conditions ∧ (∀ f q, Q.Matches f q ↔ q = H.weightedCharacterPhi f) ∧
    ∀ h, Q.phi h = H.weightedCharacterPhi

end Solution
end Rational

/-- Existence on rational points and uniqueness for fixed compatible chamber data. -/
def RationalApplicationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    UnitaryCharacter X →
    HasLatticeCoordinates M ∧ HasLatticeCoordinates X ∧
    Nonempty (Weighted.SpectralFrame M) ∧
    ∀ S : Weighted.SpectralFrame M, FullLattice (Weighted.heightLattice S.n) ∧
      (∃ (n : ℕ) (R : Finset (EuclideanSpace ℝ (Fin n))) (b : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (C : RationalChambers L S.e R b), Rational.Compatible.{u} S C ∧
          ∃ H : Rational.Solution.{u} S C, H.Laws) ∧
      ∀ {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
        {R : Finset B} {b : Submodule ℝ B} (C : RationalChambers L S.e R b),
        Rational.Compatible.{u} S C → Nonempty (Rational.Solution.{u} S C) ∧
          Subsingleton (Rational.Solution.{u} S C) ∧
          ∀ H : Rational.Solution.{u} S C, H.Laws ∧
            (¬ AdmissibleCharacter M → H.J = 0 ∧ H.weightedCharacterPhiAc = 0)

end Langlands.Stabilization.Local.WeightedPadic
