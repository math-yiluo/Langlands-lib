import Langlands.Endoscopy.Classification.NormalizerGroup

/-! # Descending normalizer characters to packet labels -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o

/-- Characters trivial on unsigned permutations and bad reflections descend if each
reflection of a good class already present in the residual parameter has its old sign. -/
def NormalizerCharacterStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x)
    (χ : p.Normalizer →* ℂ),
    (∀ σ, χ (p.permGen σ) = 1) →
    (∀ j, ¬ B.C.goodType (B.P x).group (p.gl j) → χ (p.reflGen j) = 1) →
    (∀ j, B.C.goodType (B.P x).group (p.gl j) → ∀ k : (B.P p.residual).I,
      p.gl j = (B.P p.residual).block k → χ (p.reflGen j) =
        χ (p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)))) →
    ∃! θ : AddChar (B.P x).family.Full ℂ, θ.toMonoidHom.comp p.componentHom = χ

end Langlands.Endoscopy.Tempered
