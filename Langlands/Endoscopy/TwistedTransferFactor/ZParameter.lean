import Langlands.Endoscopy.TwistedTransferFactor.ZProjection
import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # The Weil parameter of a z-pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor
open Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u v
attribute [local instance] pointsTopology

namespace ZPair

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D E z J}

/-- The Galois representation on the character module of the new centre. -/
abbrev newAction (E : Type v) [Field E] [Algebra F E] (z : ZExtension H) :=
  fundamentalGroupGalois F z.H E z.isZExtension.source_reductive

/-- The Galois representation on the cocharacters of the central torus. -/
abbrev centralAction (E : Type v) [Field E] [Algebra F E] (z : ZExtension H) :=
  fundamentalGroupGalois F z.Z.toGrp E
    z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting

/-- The action of the target splitting on the new centre agrees with the dual Galois action. -/
def RespectsGalois (d : DualRealization D E z J) (σ : W →* (E ≃ₐ[F] E)) : Prop :=
  ∀ w x, d.s w * d.new x = d.new (dualAct σ (newAction E z) w x) * d.s w

namespace Hom

variable (f : Hom d)

/-- The dual-group component of the image, relative to the pinned target section. -/
def component (x : D.group) : (target J).ker :=
  ⟨f.ξ x * (d.s (source D x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, f.isMap.over, d.s_over, mul_inv_cancel]⟩

/-- Agreement with the projection for every lift of every Weil element. -/
def Induces (b : W → Points (Central E z)) : Prop :=
  ∀ x, b (source D x) = project d (f.component x)

/-- The auxiliary parameter characterized by this descent condition. -/
def parameter : W → Points (Central E z) := Classical.epsilon f.Induces

end Hom
end ZPair

open ZPair

/-- Section independence, continuity and Galois cocycle law for the auxiliary parameter.
The change under a twist of the embedding is restriction of the twist to the kernel torus. -/
def ZParameterStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (F E : Type v) [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
    (H : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D E z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) →
    ∀ (σ : W →* (E ≃ₐ[F] E)), RespectsGalois d σ → ∀ f : ZPair.Hom d,
    f.Induces f.parameter ∧ (∀ b, f.Induces b → b = f.parameter) ∧
    Continuous f.parameter ∧ IsDualCocycle σ (centralAction E z) f.parameter ∧
    (∀ x, f.parameter (source D x) = 1 ↔ (f.component x).val ∈ d.i.range) ∧
    ∀ (g : ZPair.Hom d) (ν : W → Points (New E z)),
      (∀ x, g.ξ x = d.new (ν (source D x)) * f.ξ x) →
      ∀ w, g.parameter w = pull (inclusion E z) (ν w) * f.parameter w

end Langlands.Endoscopy.TwistedTransferFactor
