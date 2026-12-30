import Langlands.Endoscopy.Archimedean.EllipticCuspTransfer
import Langlands.Endoscopy.Archimedean.EllipticCenterTransfer

/-! # Spectral parameters of the transfer on matching cuspidal tests -/

noncomputable section
open Langlands.RealReductive Langlands.Algebra.HarishChandra MeasureTheory
namespace Langlands.Endoscopy.Archimedean
open SpectralChamber EllipticTrace

universe r s t d u v w i j a b c e

/-- An elliptic vector obtained by central transfer at a specified ambient type.
The auxiliary Lie algebra and vector space may vary with the vector. -/
def InfinitesimalBlocks.Transferred {ι : Type r} {M : Type s} {N : Type t}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing ι ℝ M N} {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ}
    (B : InfinitesimalBlocks.{r,s,t,d,u,v,w} P θ ν) (δ : M →ₗ[ℝ] ℂ)
    (q : SpectralType P θ) (x : B.Dist) : Prop :=
  ∃ (T : EllipticCenterTransfer.{r,s,t,d,u,v,w,a,c} B) (y : FixedForm P θ) (z : T.V),
    typeOf P θ y = q ∧ T.AtParameter δ y z ∧ x = T.transfer z

/-- An affine description of the center map on matching pairs identifies the
ambient spectral types of the transferred auxiliary elliptic vectors. -/
def EllipticCuspParametersStatement : Prop :=
  ∀ {ι : Type r} {M : Type s} {N : Type t} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (θ : P.Aut) (δ : M →ₗ[ℝ] ℂ)
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ {P₀ : ParabolicPair R} {A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {S : Set (NormalizerLift.{u,v,w} B ω)}
      (F : Coordinates.{d,u,v,w,i,j} P₀ A μ S) (C : CuspTransform F)
      (W : CentralSubspace.{a,b,c,e}) (m : CuspMatching C W)
      {H : LieSubalgebra ℂ R.complexLieAlgebra} (D : SpectralCartan P H)
      (T : H ≃ₗ[ℂ] H) (ht : ∀ x, T (D.cochar x) = D.cochar (θ • x))
      (ν : H →ₗ[ℂ] ℂ) (hc : Compatible H T ν {χ | block P₀ A μ S χ ≠ ⊥})
      (K : LieSubalgebra ℂ W.R.complexLieAlgebra), IsSplitCartan K →
    ∀ (J : H →ₗ[ℂ] K) (b₀ : H →ₗ[ℂ] ℂ), CartanPullback.Realizes J b₀ m.ρ →
      CartanPullback.RespectsOrbits J b₀ ∧ (∃! τ, m.Realizes τ) ∧
      ∀ (hd : F.Diagonal) τ, m.Realizes τ → ∀ χ, ∀ z ∈ W.part χ,
        ∀ Λ, IsHarishChandraParameter K Λ χ → ∀ y : FixedForm P θ,
          InOrbit P (D.coords (Λ.comp J + b₀)) (δ + y.val) →
          InfinitesimalBlocks.Transferred.{r,s,t,d,i,d,j,a,c}
            (F.toBlocks hd θ D T ht ν hc) δ (typeOf P θ y) (τ z)

end Langlands.Endoscopy.Archimedean
