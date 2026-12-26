import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition
import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparation
import Mathlib.Analysis.Fourier.Inversion

/-! # Uniform choice of the multiplier and exceptional frequencies in X.7.2 -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical Manifold ContDiff TensorProduct
  RealInnerProductSpace Topology FourierTransform
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.RealReductive Langlands.Algebra.HarishChandra
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.PeakOrbit

universe v w v' w' u

/-- Coordinates for an affine imaginary displacement of Harish-Chandra
parameters, compatible with the chosen size of the real part. -/
def ImaginaryShift {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    (N : AdelicSpectralNorms D) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (ξ : A → CanonicalInfinitesimalCharacter F G D.smooth) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G D.smooth
  letI := smoothLieGroup F G D.smooth
  letI : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
  ∃ (H : LieSubalgebra ℂ L) (n : ℕ) (b : Module.Basis (Fin n) ℂ H)
      (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (Λ : H →ₗ[ℂ] ℂ)
      (T : A →ₗ[ℝ] (H →ₗ[ℂ] ℂ)),
    IsSplitCartan H ∧ T ≠ 0 ∧ (∀ p i, (T p (b i)).re = 0) ∧
    (∀ p, IsHarishChandraParameter H (Λ + T p) (ξ p)) ∧
    ∀ χ : CanonicalInfinitesimalCharacter F G D.smooth, ∀ Λ' : H →ₗ[ℂ] ℂ,
      IsHarishChandraParameter H Λ' χ → N.realSize χ = parameterSize e (fun i => (Λ' (b i)).re)

/-- The fixed compact types give a single peak for all ambient height
twists and all the displayed Levi families. The exceptional parameters of
each such family lie on finitely many parallel proper hyperplanes. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → B.Inputs N →
    ∀ (U : Set D.Test), S.AdmitsPeaks N U → ∀ g : P.A → D.Test, (∀ p, g p ∈ U) →
    (∀ p a, (g p).val a = (𝐞 (-⟪P.B.height a, p⟫) : ℂ) * (g 0).val a) →
    ∀ (L : AdelicDiscreteModel E) {J : Type} (s : Set J)
      (ξ : J → L.A → CanonicalInfinitesimalCharacter F G D.smooth),
    (∀ j ∈ s, ImaginaryShift N (ξ j)) → (∀ j ∈ s, ∀ p, D.IsHermitian (ξ j p)) →
    (∃ R : ℝ, ∀ j ∈ s, N.realSize (ξ j 0) ≤ R) →
    ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth, D.IsHermitian ν →
    (∃ T : TestTypes D.K, ∀ p, T.Contains D.infiniteCompact (g p).val) ∧
    ∃ m, S.AdmitsMultiplier U m ∧ m ν = 1 ∧
      (∃ h : ℕ → P.A → D.Test, h 0 = g ∧ ∀ n p, h n p ∈ U ∧
        (∀ i, (S.rep i).integrated (h (n+1) p) =
          m (S.infinitesimal i) • (S.rep i).integrated (h n p)) ∧
        ∀ (a : I → ℂ) χ, S.traceAt a χ (h n p) = m χ ^ n * S.traceAt a χ (g p)) ∧
      (∀ p χ, S.traceAt d χ (g p) ≠ 0 ∨ S.traceAt B.coefficients χ (g p) ≠ 0 →
        χ ≠ ν → ‖m χ‖ < 1) ∧
      ∀ j ∈ s, (∀ p, N.realSize (ξ j p) = N.realSize (ξ j 0) ∧ ‖m (ξ j p)‖ ≤ 1) ∧
        (∃ l : L.A →ₗ[ℝ] ℝ, l ≠ 0 ∧ (l '' {p | ‖m (ξ j p)‖ = 1}).Finite) ∧
        ∀ᵐ p : L.A, Tendsto (fun n : ℕ => m (ξ j p) ^ n) atTop (𝓝 0)

end Langlands.Stabilization.Local.PeakOrbit
