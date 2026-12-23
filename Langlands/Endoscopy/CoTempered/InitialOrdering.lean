import Langlands.Endoscopy.CoTempered.InitialPacking
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Unitary.Basic

/-! # Ordered induction before the unitary factor is split -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet Finsupp InitialLanglands
open Induction.BinaryTensor
open scoped Classical

universe g r i o w t v k l

namespace InitialOrdering
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {G H : LocalGroup.{g}}
    {m : HalfMultisegment Λ}

/-- The general linear factors of a standard induction in their given order. -/
abbrev product (L : S.Induced G H m) := FiniteTensor.external fun j =>
  ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).representation

/-- One embedding after ordering all general linear factors. The residual
factor is the full admissible unitary induction with the specified counts. -/
structure Stages (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (G : LocalGroup.{g}) (P : SmoothRep.{0,g,max g r} ℂ G.X) (J : TableIrr B →₀ ℕ)
    (b : W) (y : ℕ) (M : HalfMultisegment Λ) where
  M' : HalfMultisegment Λ
  insert : Insert f b y M M'
  a : B.C.G
  L : S.Induced G (B.Y.group a) (S.opposite M')
  sorted : Monotone (fun i => (L.seg i).mid)
  Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group a).X
  finite : Y.HasFiniteLength
  adm : Y.IsAdmissible
  unitary : IsUnitarizable Y.representation
  count : ∀ π : (B.Y.group a).Irr.{g,max g r}, J ⟨a,π⟩ =
    SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity ⟨Y,finite⟩ ((B.Y.group a).model π)
  emb : P.representation.IntertwiningMap (L.model.ind (external (product L) Y.representation))
  injective : Function.Injective emb

end InitialOrdering

/-- Inducing the projections of the unitary factor gives maps with trivial
common kernel into the required ordered inductions. -/
def InitialOrderingStatement : Prop :=
  ∀ {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
    {G : LocalGroup.{g}} {P : SmoothRep.{0,g,max g r} ℂ G.X} {J : TableIrr B →₀ ℕ}
    {b : W} {y : ℕ} {M : HalfMultisegment Λ},
    InitialOrdering.Stages S f G P J b y M → Nonempty (InitialPacking.Ordered S f G P J b y M)

end Langlands.Endoscopy.CoTempered
