import Langlands.Endoscopy.Archimedean.EllipticCharacterBlocks

/-! # Central invariant subspaces in the elliptic trace span -/

noncomputable section
open Langlands.RealReductive MeasureTheory
namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace EllipticTrace

/-- A subspace of actual elliptic traces preserved by central differentiation.
The data may be taken on an auxiliary twisted group. -/
structure CentralSubspace where
  𝔸 : Type d
  [ring : Ring 𝔸]
  [algebra : Algebra ℝ 𝔸]
  [finite : FiniteDimensional ℝ 𝔸]
  [topology : TopologicalSpace 𝔸]
  [moduleTopology : IsModuleTopology ℝ 𝔸]
  G : Type u
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [measurable : MeasurableSpace G]
  [borel : BorelSpace G]
  R : RealReductiveGroup 𝔸 G
  inner : R.IsInnerType
  X : Type v
  B : TwistedSpace G X
  ω : G →* ℂ
  P₀ : ParabolicPair R
  θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra
  μ : Measure G
  [haar : μ.IsHaarMeasure]
  S : Set (NormalizerLift.{u,v,w} B ω)
  traces : Submodule ℂ (Functional R B)
  elliptic : traces ≤ space P₀ θ μ S
  D : R.envelopingCenter →ₐ[ℂ] Module.End ℂ (OmegaRepresentation.tests R B)
  central : IsTwistedCentralTest R B D
  invariant : ∀ z (y : traces), (D z).dualMap y.val ∈ traces

namespace CentralSubspace
attribute [instance] ring algebra finite topology moduleTopology group top topGroup measurable borel haar

variable (W : CentralSubspace.{d,u,v,w})

/-- Central derivatives on distributions, transposed from the tests. -/
def act (z : W.R.envelopingCenter) : Module.End ℂ W.traces :=
  (W.D z).dualMap.restrict (fun y hy => W.invariant z ⟨y,hy⟩)

/-- The intersection with the ambient block for the specified character. -/
def part (χ : W.R.envelopingCenter →ₐ[ℂ] ℂ) : Submodule ℂ W.traces :=
  (block W.P₀ W.θ W.μ W.S χ).comap W.traces.subtype

end CentralSubspace
end EllipticTrace

/-- The invariant subspace is spanned by its intersections with the elliptic
trace blocks. Each intersection is exactly the indicated joint eigenspace. -/
def EllipticCentralSubspaceStatement : Prop :=
  ∀ W : EllipticTrace.CentralSubspace.{d,u,v,w}, (⨆ χ, W.part χ) = ⊤ ∧
    ∀ χ (y : W.traces), y ∈ W.part χ ↔ ∀ z, W.act z y = χ z • y

end Langlands.Endoscopy.Archimedean
