import Langlands.Endoscopy.Archimedean.SpectralCartan
import Langlands.Endoscopy.Archimedean.TwistedSpectralOrbit
import Langlands.Endoscopy.Archimedean.SpectralRows

/-! # Spectral labels for elliptic blocks with an enveloping center action -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open Langlands.RealReductive SpectralChamber

universe u v w a b c d

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (θ : P.Aut) (ω : M →ₗ[ℝ] ℂ)

/-- One Levi's elliptic blocks. The local labels distinguish the characters of
its enveloping center. Twisting the parameter by the automorphism or translating
it by the character differential gives the same new central character. -/
structure InfinitesimalBlocks where
  L : Type a
  [lie : LieRing L]
  [alg : LieAlgebra ℂ L]
  [finite : FiniteDimensional ℂ L]
  H : LieSubalgebra ℂ L
  cartan : SpectralCartan P H
  twist : H ≃ₗ[ℂ] H
  twist_cochar : ∀ m, twist (cartan.cochar m) = cartan.cochar (θ • m)
  shift : H →ₗ[ℂ] ℂ
  differential : cartan.coords shift = ω
  Index : Type b
  LocalType : Type c
  Dist : Type d
  [normed : NormedAddCommGroup Dist]
  [inner : InnerProductSpace ℂ Dist]
  blocks : PW.Blocks LocalType Dist
  coord : blocks.Coordinates Index
  χ : LocalType → Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ
  distinct : Function.Injective χ
  twisted : ∀ ξ, ∃ Λ χ', IsHarishChandraParameter H Λ (χ ξ) ∧
    IsHarishChandraParameter H (Λ.comp twist.toLinearMap) χ' ∧
    IsHarishChandraParameter H (Λ + shift) χ'
  act : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → Module.End ℂ Dist
  diagonal : ∀ ξ z, z ∈ blocks.subspace ξ → ∀ Z, act Z z = χ ξ Z • z

attribute [instance] InfinitesimalBlocks.lie InfinitesimalBlocks.alg InfinitesimalBlocks.finite
  InfinitesimalBlocks.normed InfinitesimalBlocks.inner

namespace InfinitesimalBlocks

variable {P θ ω} (B : InfinitesimalBlocks P θ ω)

abbrev Center := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ B.L)

/-- Use the given ambient labels without changing the blocks or basis. -/
def characters (j : B.LocalType → SpectralType P θ) : PW.Levi.Characters (SpectralType P θ) where
  Index := B.Index
  LocalType := B.LocalType
  Dist := B.Dist
  blocks := B.blocks
  coord := B.coord
  ambient := j
  Center := B.Center
  act := B.act
  χ ξ := B.χ ξ
  diagonal := B.diagonal
  separates _ _ h := congrArg j (B.distinct (AlgHom.ext h))

/-- Each local character has the prescribed ambient orbit intersection for
all its Harish-Chandra parameters. -/
def Labels (δ : M →ₗ[ℝ] ℂ) (j : B.LocalType → SpectralType P θ) : Prop :=
  ∀ ξ Λ, IsHarishChandraParameter B.H Λ (B.χ ξ) → ∀ y : FixedForm P θ,
    typeOf P θ y = j ξ ↔ InOrbit P (B.cartan.coords Λ) (δ + y.val)

end InfinitesimalBlocks

/-- Canonical ambient labels with finite fibres. A nonzero eigendistribution
with a parameter in the given orbit belongs to a local character of that type. -/
def SpectralCharacterLabelsStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [Finite ι]
    [P.IsCrystallographic] (f : Module.Dual ℝ M), (∀ i, f (P.root i) ≠ 0) →
    ∀ θ : P.Aut, (∀ i, 0 < f (P.root i) ↔ 0 < f (θ • P.root i)) →
    ∀ δ ω : M →ₗ[ℝ] ℂ, (∀ w : P.weylGroup, ∀ m, δ (w • m) = δ m) →
    (∀ m, δ (θ • m) = δ m + ω m) → ∀ B : InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω,
    (∃! j, B.Labels δ j) ∧ ∀ j, B.Labels δ j →
      (∀ t, {ξ | (B.characters j).ambient ξ = t}.Finite) ∧
      ∀ z : B.Dist, z ≠ 0 → ∀ (ψ : B.Center →ₐ[ℂ] ℂ) Λ, IsHarishChandraParameter B.H Λ ψ →
        (∀ Z, B.act Z z = ψ Z • z) → ∀ y : FixedForm P θ,
        InOrbit P (B.cartan.coords Λ) (δ + y.val) →
        ∃ ξ, B.χ ξ = ψ ∧ (B.characters j).ambient ξ = typeOf P θ y

end Langlands.Endoscopy.Archimedean
