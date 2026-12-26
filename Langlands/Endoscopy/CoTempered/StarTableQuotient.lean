import Langlands.Endoscopy.CoTempered.TableJacquet
import Langlands.Representation.Smooth.IsotypicQuotient

/-! # Quotient extraction for a positive entry of a Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
universe t v k i g r o u

namespace StarTableQuotient
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)

/-- The particular normalized Jacquet module used to count the table entries. -/
def jacquet (π : SmoothRep.{0,g,r} ℂ (B.Y.group H).X) : SmoothRep.{0,g,r} ℂ L.M :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  (normalizedJacquetFunctor L.U L.M L.closed L.decomp.levi_le_normalizer).obj π

/-- The tensor in the coordinates of the table Levi. -/
def tensor (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E))
    (τ : SmoothRep.{0,g,r} ℂ (B.Y.group H').X) :
    Representation ℂ L.M (TensorProduct ℂ ρ τ) :=
  (outerTensor ρ.representation τ.representation).comp L.equiv.toMonoidHom

end StarTableQuotient
open StarTableQuotient

/-- Positive multiplicity gives a quotient with the same general linear factor
and a possibly new residual class of positive multiplicity. -/
def StarTableQuotientStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n), 0 < n →
      ∀ (π : SmoothRep.{0,g,r} ℂ (B.Y.group H).X)
        (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) (a : (B.Y.group H').Irr.{g,r}),
        IsAdmissible (jacquet L π).representation → ρ.IsIrreducible →
        IsSupercuspidal ρ.representation → ∀ m : ℕ, 0 < m →
        L.Multiplicity π ρ ((B.Y.group H').model a) m →
        ∃ b : (B.Y.group H').Irr.{g,r},
          (∃ f : (jacquet L π).representation.IntertwiningMap
            (tensor L ρ ((B.Y.group H').model b)), Function.Surjective f) ∧
          ∀ l, L.Multiplicity π ρ ((B.Y.group H').model b) l → 0 < l

end Langlands.Endoscopy.CoTempered
