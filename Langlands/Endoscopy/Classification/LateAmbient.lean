import Langlands.Endoscopy.Classification.LateGlobalization
import Langlands.Endoscopy.Classification.LateHeckeFibre

/-! # Ambient linear parameters for late globalization -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open GlobalPacket Parameter Parameter.GlobalGL Langlands.Stabilization.Global

universe u v w i g r o a

namespace PacketTable.Globalization
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

def linear : LinearParameters (fixedData Γ.c) x.G.degree :=
  ⟨⟨Γ.blocks.sum, Γ.degree⟩, Γ.blocks.selfDual⟩

variable {A : CuspidalData.{a}} (j : Late.CuspidalEmbedding Γ.c A)

/-- Spectral data are compared only on the parents of the given sum. -/
structure Transport : Prop where
  twist : ∀ τ : HeckeRelabel A,
    ((j.relabel τ).parameter Γ.blocks Γ.degree).val.val =
      τ.act (j.parameter Γ.blocks Γ.degree).val.val
  generic : Generic (j.parameter Γ.blocks Γ.degree).val.val ↔ Generic Γ.blocks.sum
  components : ∀ {k : LocalKind} {Y : Type u} [Group Y] [TopologicalSpace Y]
    (f : Components (fixedData Γ.c) k Y) (h : Components A k Y),
    (∀ b ∈ Γ.blocks.sum, h b.m (j.incl b.m b.label) = f b.m b.label) →
    localize h (j.parameter Γ.blocks Γ.degree).val.val = localize f Γ.blocks.sum
  polynomial : ∀ (φ : LinearParameters.Localizations (fixedData Γ.c))
    (ρ : LinearParameters.Localizations A),
    (∀ b ∈ Γ.blocks.sum, lClassOf (ρ b.m (j.incl b.m b.label)) = lClassOf (φ b.m b.label)) →
    ∀ q : ℕ, LinearParameters.polynomial ρ q (j.parameter Γ.blocks Γ.degree) =
      LinearParameters.polynomial φ q Γ.linear
  coordinates : ∀ (μ : ∀ m, FixedClass Γ.c m → Fin m → ℂ)
    (ν : ∀ m, A.Class m → Fin m → ℂ),
    (∀ b ∈ Γ.blocks.sum,
      Finset.univ.val.map (LinearParameters.shifted (ν b.m (j.incl b.m b.label))) =
      Finset.univ.val.map (LinearParameters.shifted (μ b.m b.label))) →
    LinearParameters.coordinates ν (j.parameter Γ.blocks Γ.degree) =
      LinearParameters.coordinates μ Γ.linear

end PacketTable.Globalization

def LateAmbientStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    {A : CuspidalData.{a}} (j : Late.CuspidalEmbedding Γ.c A), Γ.Transport j

end Langlands.Endoscopy.Classification
