import Langlands.Endoscopy.TwistedTransferFactor.ZParameter

/-! # Comparing the embeddings for a fixed z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor

universe u v
attribute [local instance] pointsTopology

namespace ZPair

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D E z J}

/-- Left multiplication by a function with values in the new centre. -/
def IsTwist (f g : Hom d) (ν : W → Points (New E z)) : Prop :=
  ∀ x, g.ξ x = d.new (ν (source D x)) * f.ξ x

end ZPair

open ZPair

/-- The continuous cocycles in the new centre act simply transitively on the maps of
z-pairs with fixed realization, and the auxiliary parameter transforms by restriction. -/
def ZTwistStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (F E : Type v) [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
    (H : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D E z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) →
    ∀ (σ : W →* (E ≃ₐ[F] E)), RespectsGalois d σ → ∀ f : ZPair.Hom d,
    (∀ g : ZPair.Hom d, ∃! ν, IsTwist f g ν) ∧
    (∀ (g : ZPair.Hom d) (ν : W → Points (New E z)), IsTwist f g ν →
      Continuous ν ∧ IsDualCocycle σ (newAction E z) ν ∧
      g.parameter = ((pull (inclusion E z)) ∘ ν) * f.parameter) ∧
    (∀ ν, Continuous ν → IsDualCocycle σ (newAction E z) ν → ∃! g, IsTwist f g ν)

end Langlands.Endoscopy.TwistedTransferFactor
