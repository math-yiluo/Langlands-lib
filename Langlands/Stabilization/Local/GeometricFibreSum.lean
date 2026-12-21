import Langlands.Stabilization.Local.EndoscopicFibre
import Langlands.Stabilization.Local.GeometricWeights

/-! # The finite sums over one stable fibre in Mœglin–Waldspurger X.3.2 -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Parameter GeometricIndices

universe u v

/-- The pair indexed by a datum and one of its matching stable classes. -/
def fibrePair {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] {θ : M ≅ M} {W : Type v} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n} (A : EllipticCharts θ L b)
    (g : Regular θ) (D : ↥A.data) (z : (A.charts D).Classes g) : XE A g :=
  ⟨D, Quotient.mk _ z⟩

/-- In the sum over matching stable classes, pass to outer orbits and distribute
among rational classes of the source. The two inputs are freeness and I.4.17 (5). -/
def GeometricFibreSumStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {θ : M ≅ M} {W : Type v} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}
    (A : EllipticCharts θ L b) (g : Regular θ) (T : StableRepresentatives θ g)
    [Fintype ↥A.data] [∀ D : ↥A.data, Fintype ((A.charts D).Classes g)]
    [∀ D : ↥A.data, Fintype ((A.charts D).Orbits g)] [∀ D : ↥A.data, Finite D.val.val.Out],
    (∀ D : ↥A.data, (A.charts D).Free g) →
    ∃ fin : ∀ y : ↥T.reps, Finite (X y.val),
    ∀ (a : TwistedSplitComponent θ) (m : ∀ y : ↥T.reps, RegularModel θ y.val.val)
      (d : ∀ y : ↥T.reps, EllipticMeasure a y.val (m y)) (S : SplitCentreAction θ)
      (t : ℝ) (r : XE A g → ℕ) (v' : XE A g → ℝ),
    (∀ D : ↥A.data, dTheta (A.charts D).norm = t) →
    (∀ e, 0 < r e) → (∀ e, 0 < v' e) →
    (∀ (e : XE A g) (y : ↥T.reps), endoscopicCoefficient S e.1.val =
      (Nat.card e.1.val.val.Out : ℝ)⁻¹ * (r e : ℝ) * (v' e)⁻¹ * (dTheta (A.charts e.1).norm)⁻¹ *
        (k y.val : ℝ)⁻¹ * fullVolume (d y)) →
    ∀ f : XE A g → ℂ,
    let term := fun e : XE A g =>
      ((endoscopicCoefficient S e.1.val * (r e : ℝ)⁻¹ * v' e : ℝ) : ℂ) * f e
    let weight := fun y : ↥T.reps =>
      letI := fin y
      (iPrime (d y) * t⁻¹ * (x y.val (m y)) ^ 2 : ℝ)
    (∑ D : ↥A.data, ∑ z : (A.charts D).Classes g, term (fibrePair A g D z)) =
      ∑ e : XE A g, (Nat.card e.1.val.val.Out : ℂ) * term e ∧
    (∑ e : XE A g, (Nat.card e.1.val.val.Out : ℂ) * term e) =
      ∑ y : ↥T.reps, (weight y : ℂ) * ∑ e : XE A g, f e

end Langlands.Stabilization.Local
