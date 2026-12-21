import Langlands.Stabilization.Local.GeometricIndices
import Langlands.Stabilization.Local.EndoscopicCoefficient
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # From the stable coefficient to rational weights in Mœglin–Waldspurger X.3.2 -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GeometricIndices Endoscopy.Data Endoscopy.Parameter

universe u v

attribute [local instance] GeometricIndices.pointTopology GeometricIndices.pointMeasurable
  GeometricIndices.pointBorel GeometricIndices.pointGroup
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Count each rational component once, with the quotient measure on the neutral component. -/
def GeometricIndices.fullVolume {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : M ≅ M} {a : TwistedSplitComponent θ} {g : Regular θ} {m : RegularModel θ g.val}
    (d : EllipticMeasure a g m) : ℝ :=
  letI := Fintype.ofFinite (IdentityComponent.RationalComponentQuotient m.Z)
  ∑ _ : IdentityComponent.RationalComponentQuotient m.Z, d.quotient.ν.real Set.univ

/-- A matching row through `g` consists of the stable class and enumerates `X(g)`. -/
def MatchingClasses : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {M H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] {θ : M ≅ M} {φ : H ≅ H} {ψ : J ≅ J},
    IsConnectedReductive M → ∀ (N : NormData θ φ) (E : Auxiliary φ ψ)
      (δ : Regular ψ) (g : Regular θ), g.val ∈ N.locus E δ →
    (∀ z : rationalPoints M, z ∈ N.locus E δ ↔ geometricConjugate θ g.val z) ∧
    ∀ R : N.Representatives E δ, (∃ T : StableRepresentatives θ g, T.reps = R.reps) ∧
      Finite (X g) ∧ k g = R.reps.card

/-- Distribute the coefficient of X.3.2 (1) along a nonempty row using I.4.17 (5). -/
def RationalWeights : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] {M H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : M ≅ M} {φ : H ≅ H} {ψ : J ≅ J}, IsConnectedReductive M →
    ∀ (N : NormData θ φ) (E : Auxiliary φ ψ) (δ : Regular ψ) (R : N.Representatives E δ),
    R.reps.Nonempty → ∃ fin : ∀ y : ↥R.reps, Finite (X y.val),
    ∀ (a : TwistedSplitComponent θ) (m : ∀ y : ↥R.reps, RegularModel θ y.val.val)
      (d : ∀ y : ↥R.reps, EllipticMeasure a y.val (m y)) (S : SplitCentreAction θ)
      {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
      {b : W → ComplexGL L.n} (D : {D : EndoscopicDatum L b // D.IsElliptic})
      [Finite D.val.Out] (r : ℕ) (v' : ℝ), 0 < r → 0 < v' →
    (∀ y : ↥R.reps, endoscopicCoefficient S D = (Nat.card D.val.Out : ℝ)⁻¹ * (r : ℝ) *
      v'⁻¹ * (dTheta N)⁻¹ * (k y.val : ℝ)⁻¹ * fullVolume (d y)) →
    let weight := fun y : ↥R.reps =>
      letI := fin y
      (dTheta N)⁻¹ * (x y.val (m y)) ^ 2 * iPrime (d y)
    let stable := endoscopicCoefficient S D * Nat.card D.val.Out * (r : ℝ)⁻¹ * v'
    (∀ y : ↥R.reps, stable / (k y.val : ℝ) = weight y) ∧ stable = ∑ y : ↥R.reps, weight y

/-- Matching classes and the passage from stable to rational coefficients in X.3.2. -/
def GeometricWeightsStatement : Prop := MatchingClasses.{u} ∧ RationalWeights.{u,v}

end Langlands.Stabilization.Local
