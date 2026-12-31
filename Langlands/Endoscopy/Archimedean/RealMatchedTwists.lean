import Langlands.Endoscopy.Archimedean.KSpaceTraceRows
import Langlands.Endoscopy.Archimedean.TwistedSpectralCoefficients

/-! # From unitary matching identities to spectral rows on real components -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open SpectralChamber PW PW.Levi PW.Levi.Characters InfinitesimalBlocks GeometricTransfer
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable

universe u v w a b c d e r l s t n

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut}
  {A : Tests.{0,0}} (T : TraceModel.{0,0,v,l,b,c,d,a,s,t,n} A (SpectralType P θ))

/-- Identify the characters of a component with those of infinitesimal
blocks, in a common ambient parameter space. -/
structure BlockPresentation where
  ω : M →ₗ[ℝ] ℂ
  δ : M →ₗ[ℝ] ℂ
  B : T.Levi → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω
  j : ∀ a, (B a).LocalType → SpectralType P θ
  labels : ∀ a, (B a).Labels δ (j a)
  agrees : T.C = family B j

/-- The component transform in the identified blocks. -/
def BlockPresentation.transform (D : BlockPresentation T) :
    A.test →ₗ[ℂ] Families (data (family D.B D.j)) := by
  rw [← D.agrees]
  exact T.Φ

variable {K : MW.KSpace} (C : KOrbital.Data K) (Y : RealStable)
  (R : ∀ i, (C i).Rows Y.E) (k : Compacts C)
  (S : ∀ i, TraceModel.{0,0,v,l,b,c,d,a,s,t,n} (tests C k i) (SpectralType P θ))
  (D : ∀ i, BlockPresentation (S i))

/-- Each component uses one finite combination of twists of transferred
vectors for the imaginary parameter identities on all matching pairs. -/
def ImaginaryMatches (q : SpectralType P θ) {m : ℕ} (χ : Parameter m → Y.SI →ₗ[ℂ] ℂ) : Prop :=
  ∀ i, ∃ F ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,0} (D i).B (D i).j (D i).δ
    ((D i).transform (S i)) q m, ∀ z : imaginary m, ∀ f g,
      ComponentMatches C Y R i f g → χ z.val (Y.orbital.proj g) = F z.val f

/-- The entire character identities hold with unique component rows and
uniform finite spectral expansions, hence give the matching trace condition. -/
def RealMatchedTwistsStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut}
    {K : MW.KSpace} (C : KOrbital.Data K) (Y : RealStable) [IsAffineHom Y.J.X.hom]
    (R : ∀ i, (C i).Rows Y.E), RegularMatching C Y R →
  ∀ (k : Compacts C)
    (S : ∀ i, TraceModel.{0,0,v,l,b,c,d,a,s,t,n} (tests C k i) (SpectralType P θ))
    (D : ∀ i, BlockPresentation (S i)) (q : SpectralType P θ)
    {m : ℕ} (χ : Parameter m → Y.SI →ₗ[ℂ] ℂ), (∀ g, Differentiable ℂ (fun z => χ z g)) →
    ImaginaryMatches.{u,v,w,a,b,c,d,e,r,l,s,t,n} C Y R k S D q χ →
    (∀ i, ∃! F : Parameter m → (tests C k i).test → ℂ,
      Expansion (S i).C (S i).Φ q F ∧
      ∀ z f g, ComponentMatches C Y R i f g → χ z (Y.orbital.proj g) = F z f) ∧
    ∀ z, MatchedTrace C Y R k S q (χ z)

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real
