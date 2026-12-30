import Langlands.Endoscopy.Archimedean.EllipticTraceCoordinates
import Langlands.Endoscopy.Archimedean.PaleyWienerSplit

/-! # Recovering an elliptic trace from its restriction to cuspidal tests -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean MeasureTheory
namespace Langlands.Endoscopy.Archimedean

universe d u v w i j

namespace EllipticTrace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P₀ : ParabolicPair R} {A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra} {μ : Measure G}
  {S : Set (NormalizerLift.{u,v,w} B ω)} (F : Coordinates.{d,u,v,w,i,j} P₀ A μ S)

/-- The elliptic twist variables and basis sizes. -/
abbrev Coordinates.parameters := PW.uniformData F.blocks.dim (fun k => F.blocks.size (F.coord.label k))

/-- Data required of a cuspidal transform on a subspace of twisted tests. -/
structure CuspTransform where
  cusp : Submodule ℂ (OmegaRepresentation.tests R B)
  pw : cusp →ₗ[ℂ] F.parameters.Space
  onto : Function.Surjective pw
  at_zero : ∀ f k, F.parameters.read (pw f) k 0 = F.pair (F.coord.basis k) f.val
  finite : F.parameters.FiniteSublevels
  D : R.envelopingCenter →ₐ[ℂ] Module.End ℂ (OmegaRepresentation.tests R B)
  central : IsTwistedCentralTest R B D
  stable : ∀ z (f : cusp), D z f.val ∈ cusp

namespace CuspTransform
variable {F} (C : CuspTransform F)

def deriv (z : R.envelopingCenter) (f : C.cusp) : C.cusp := ⟨C.D z f.val, C.stable z f⟩

/-- Restriction of the elliptic distribution to the chosen tests. -/
def restrict : F.Dist →ₗ[ℂ] (C.cusp →ₗ[ℂ] ℂ) := C.cusp.subtype.dualMap.comp F.pair

/-- Split translations can be lifted without changing the pulled back functional. -/
def SplitFixed (L : F.parameters.Space →L[ℂ] ℂ) : Prop :=
  ∀ j t (f : C.cusp), ∃ g : C.cusp, PW.IsSplitTranslate j t (C.pw f) (C.pw g) ∧
    L (C.pw g) = L (C.pw f)

end CuspTransform
end EllipticTrace

open EllipticTrace in
/-- A split invariant central eigenfunctional corresponds to a unique elliptic
vector on the cuspidal tests. Its character controls the trace on all tests. -/
def EllipticCuspEigenStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ {P₀ : ParabolicPair R} {A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {S : Set (NormalizerLift.{u,v,w} B ω)}
      (F : Coordinates.{d,u,v,w,i,j} P₀ A μ S) (C : CuspTransform F),
    Function.Injective C.restrict ∧
    ∀ (L : F.parameters.Space →L[ℂ] ℂ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ),
      C.SplitFixed L → (∀ z f, L (C.pw (C.deriv z f)) = ψ z * L (C.pw f)) →
      ∃ x : F.Dist, (∀ f : C.cusp, F.pair x f.val = L (C.pw f)) ∧
        F.pair x ∈ block P₀ A μ S ψ ∧ (∀ z, F.act z x = ψ z • x) ∧
        ∀ k ∈ (F.coord.basis.repr x).support, (F.coord.label k).val = ψ

end Langlands.Endoscopy.Archimedean
