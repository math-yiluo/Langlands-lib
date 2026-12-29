import Langlands.Endoscopy.Archimedean.EllipticCharacterBlocks
import Langlands.Endoscopy.Archimedean.SpectralCharacterLabels

/-! # Infinitesimal blocks in orthogonal coordinates on elliptic traces -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean Langlands.Algebra.LieEnvelopingEquiv
open MeasureTheory
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v w i j a b c

namespace EllipticTrace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  (P₀ : ParabolicPair R) (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (μ : Measure G)
  (S : Set (NormalizerLift.{u,v,w} B ω))

/-- Use exactly the characters with a nonzero trace space. -/
abbrev Label := {χ // block P₀ A μ S χ ≠ ⊥}

/-- An orthogonal basis in a space paired faithfully with the tests. Character
membership is only required on the individual basis vectors. -/
structure Coordinates where
  Index : Type i
  Dist : Type j
  [normed : NormedAddCommGroup Dist]
  [inner : InnerProductSpace ℂ Dist]
  blocks : PW.Blocks (Label P₀ A μ S) Dist
  coord : blocks.Coordinates Index
  pair : Dist →ₗ[ℂ] Functional R B
  injective : Function.Injective pair
  range : LinearMap.range pair = space P₀ A μ S
  basis_mem : ∀ k, pair (coord.basis k) ∈ block P₀ A μ S (coord.label k).val

attribute [instance] Coordinates.normed Coordinates.inner

namespace Coordinates

variable {P₀ A μ S} (F : Coordinates.{d,u,v,w,i,j} P₀ A μ S)

/-- Multiply each basis vector by its central character. -/
def act (z : R.envelopingCenter) : Module.End ℂ F.Dist :=
  F.coord.basis.constr ℂ fun k => (F.coord.label k).val z • F.coord.basis k

def Diagonal : Prop := ∀ ξ x, x ∈ F.blocks.subspace ξ → ∀ z, F.act z x = ξ.val z • x

end Coordinates

variable {P₀ A μ S}

/-- Compatibility with the twisted Cartan action on all the nonzero blocks. -/
def Compatible (H : LieSubalgebra ℂ R.complexLieAlgebra) (T : H ≃ₗ[ℂ] H)
    (ν₀ : H →ₗ[ℂ] ℂ) (L : Set (R.envelopingCenter →ₐ[ℂ] ℂ)) : Prop :=
  ∀ χ ∈ L, ∃ Λ ψ, IsHarishChandraParameter H Λ χ ∧
    IsHarishChandraParameter H (Λ.comp T.toLinearMap) ψ ∧
    IsHarishChandraParameter H (Λ + ν₀) ψ

/-- Insert the actual representation data into the ambient spectral labeling
construction, keeping the same orthogonal coordinates. -/
def Coordinates.toBlocks (F : Coordinates.{d,u,v,w,i,j} P₀ A μ S) (hd : F.Diagonal)
    {ι : Type a} {M : Type b} {N : Type c} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (θ : P.Aut)
    {H : LieSubalgebra ℂ R.complexLieAlgebra} (C : SpectralCartan P H)
    (T : H ≃ₗ[ℂ] H) (ht : ∀ m, T (C.cochar m) = C.cochar (θ • m))
    (ν₀ : H →ₗ[ℂ] ℂ) (hc : Compatible H T ν₀ {χ | block P₀ A μ S χ ≠ ⊥}) :
    InfinitesimalBlocks P θ (C.coords ν₀) where
  L := R.complexLieAlgebra
  H := H
  cartan := C
  twist := T
  twist_cochar := ht
  shift := ν₀
  differential := rfl
  Index := F.Index
  LocalType := Label P₀ A μ S
  Dist := F.Dist
  blocks := F.blocks
  coord := F.coord
  χ := fun ξ => ξ.val
  distinct := Subtype.val_injective
  twisted := fun ξ => hc ξ.val ξ.property
  act := F.act
  diagonal := hd

end EllipticTrace

open EllipticTrace in
/-- Recover the full blocks, action on tests and parameter compatibility from
elliptic realizations and the membership of the paired basis vectors. -/
def EllipticTraceCoordinatesStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ (P₀ : ParabolicPair R) (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} (S : Set (NormalizerLift.{u,v,w} B ω)),
    (∀ F : Coordinates.{d,u,v,w,i,j} P₀ A μ S, F.Diagonal ∧
      (∀ ξ, (F.blocks.subspace ξ).map F.pair = block P₀ A μ S ξ.val) ∧
      ∀ D, IsTwistedCentralTest R B D → ∀ z (L : Module.End ℂ F.Dist),
        (∀ x f, F.pair (L x) f = F.pair x (D z f)) ↔ L = F.act z) ∧
    ∀ [TopologicalSpace X], B.IsTopological → ∀ p : X, IsTwistedDifferential R B p A →
      ∀ η : centralDual R.complexLieAlgebra,
      (∀ Y : R.lieAlgebra, HasDerivAt (fun t : ℝ => ω (R.exp (t • Y)))
        (η.val ((1 : ℂ) ⊗ₜ[ℝ] Y)) 0) →
      ∀ H : LieSubalgebra ℂ R.complexLieAlgebra, Langlands.Algebra.HarishChandra.IsSplitCartan H →
      ∀ T, IsCartanRepresentative H (center (enveloping (complex A))) T →
        Compatible H T (η.val.comp H.incl.toLinearMap) {χ | block P₀ A μ S χ ≠ ⊥}

end Langlands.Endoscopy.Archimedean
