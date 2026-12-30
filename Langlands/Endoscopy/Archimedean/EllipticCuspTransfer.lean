import Langlands.Endoscopy.Archimedean.EllipticCuspEigen
import Langlands.Endoscopy.Archimedean.EllipticCentralSubspace

/-! # Elliptic spectral transfer from matching cuspidal tests -/

noncomputable section
open Langlands.RealReductive MeasureTheory
namespace Langlands.Endoscopy.Archimedean

universe d u v w i j a b c e

namespace EllipticTrace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P₀ : ParabolicPair R} {A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra} {μ : Measure G}
  {S : Set (NormalizerLift.{u,v,w} B ω)} {F : Coordinates.{d,u,v,w,i,j} P₀ A μ S}
  (C : CuspTransform F) (W : CentralSubspace.{a,b,c,e})

/-- Hypotheses on matching representatives of geometric transfer. A linear
choice of representatives is unnecessary. Split translation on the auxiliary
side is expressed after evaluation by the indicated trace subspace. -/
structure CuspMatching where
  related : C.cusp → OmegaRepresentation.tests W.R W.B → Prop
  total : ∀ f, ∃ g, related f g
  pullback : ∀ y : W.traces, ∃ L : F.parameters.Space →L[ℂ] ℂ,
    ∀ f g, related f g → L (C.pw f) = y.val g
  split : ∀ j t f g, related f g → ∃ f' g', related f' g' ∧
    PW.IsSplitTranslate j t (C.pw f) (C.pw f') ∧ ∀ y : W.traces, y.val g' = y.val g
  ρ : R.envelopingCenter →ₐ[ℂ] W.R.envelopingCenter
  central : ∀ z f g, related f g → related (C.deriv z f) (W.D (ρ z) g)

variable {C W} (M : CuspMatching C W)

/-- The trace identity on all matching pairs in the relation. -/
def CuspMatching.Realizes (τ : W.traces →ₗ[ℂ] F.Dist) : Prop :=
  ∀ (y : W.traces) f g, M.related f g → F.pair (τ y) f.val = y.val g

end EllipticTrace

open EllipticTrace in
/-- The unique linear transfer to the elliptic trace span intertwines central
operators and has a finite row in the pulled back block for each joint eigenvector. -/
def EllipticCuspTransferStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ {P₀ : ParabolicPair R} {A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {S : Set (NormalizerLift.{u,v,w} B ω)}
      (F : Coordinates.{d,u,v,w,i,j} P₀ A μ S) (C : CuspTransform F),
    ∀ (W : CentralSubspace.{a,b,c,e}) (M : CuspMatching C W),
      (∃! τ, M.Realizes τ) ∧ ∀ τ, M.Realizes τ →
        (∀ z y, F.act z (τ y) = τ (W.act (M.ρ z) y)) ∧
        ∀ χ, ∀ y ∈ W.part χ, F.pair (τ y) ∈ block P₀ A μ S (χ.comp M.ρ) ∧
          ∀ k ∈ (F.coord.basis.repr (τ y)).support, (F.coord.label k).val = χ.comp M.ρ

end Langlands.Endoscopy.Archimedean
