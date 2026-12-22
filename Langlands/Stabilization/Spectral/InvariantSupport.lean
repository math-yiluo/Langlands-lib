import Langlands.TraceFormula.TwistedDiscrete.SelectionTwistShift
import Langlands.TraceFormula.TwistedDiscrete.LabelOrthogonality
import Langlands.Stabilization.Spectral.RestrictedSlice

/-! # Invariance of contributing discrete labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The infinitesimal equation in terms of the inverse differential on the
complexified enveloping algebra and the differential of the twisting character. -/
def CompatibleInfinitesimal {M : Type} [Group M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {HM : Type} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM) [I.Boundaryless]
    {N : Type} [Group N] [TopologicalSpace N] [ChartedSpace HM N] [LieGroup I ∞ N]
    [LieGroup I (minSmoothness ℝ 3) N] (inc : N →* M) (θ : M ≃* M) (χ : M →* Circle)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N)) →ₐ[ℂ] ℂ) :
    Prop :=
  ∀ (σ : N ≃* N), ContMDiff I I ∞ σ.symm → (∀ g, inc (σ g) = θ (inc g)) →
    ∀ (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (inc y) : ℂ)))
      (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N)),
      (∀ (a : ℂ) (X : GroupLieAlgebra I N),
        φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
          UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X)) →
      ∀ (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N)),
        φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N))),
        ∀ z, ν (shiftedCentral I hχ φ hφc z) = ν z

/-- The two invariance equations, testing the Hecke values only away from `V`. -/
def IsInvariantLabel {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    (V : Finset (Langlands.Global.FinitePlace F)) (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (χ : AdelicGroupPoints F G →* Circle)
    (s : Label F G hs) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  (∀ g ∈ awayPoints F G V, s.c (θ g) = (χ g : ℂ) * s.c g) ∧
    CompatibleInfinitesimal 𝓘(ℝ, smoothModel F d) (ofInfinite F G).toMonoidHom θ χ s.ν

/-- Failure of either equation annihilates every selected operator, including
all proper classes. The radius sum is unchanged on restricting to invariant labels. -/
def InvariantSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hs : SmoothOfRelativeDimension d G.X.hom)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Datum hG A),
    let K := CanonicalSelectedTrace.outside (G := G) L V
    IsCompact (K : Set (AdelicGroupPoints F G)) → (∀ k, B.θ k ∈ K ↔ k ∈ K) →
    (∀ g ∈ awayPoints F G V, B.θ g ∈ awayPoints F G V) → (∀ k ∈ K, B.ω k = 1) →
    ∀ {κ : Type w}
      {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
      {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
      [∀ l, CompleteSpace (HP l)]
      {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
      [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
      (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
        (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
      [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
      {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f Measure.haar),
      (∀ s : Label F G hs, ¬ IsInvariantLabel V B.θ B.ω s →
        (∀ p, (piDisc s L V B P hf p).main = 0 ∧ ∀ i, (piDisc s L V B P hf p).proper i = 0) ∧
        ∀ X, coefficient s L V B P hf X = 0) ∧
      ∀ (labels : Set (Label F G hs)) (radius : CanonicalInfinitesimalCharacter F G hs → ℝ) (t : ℝ),
        atRadius L V B P hf labels radius t =
          atRadius L V B P hf {s ∈ labels | IsInvariantLabel V B.θ B.ω s} radius t

end Langlands.Stabilization.Spectral
